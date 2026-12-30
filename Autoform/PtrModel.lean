import Autoform.Lang.Core.Semantics

/-!
# Element-typed C pointer operations, checked (spec 011 Plan B, W2; research.md §31)

`Expr.tagElem` records an array object's element size; `Expr.ptrAdd`/`ptrDiff`/`ptrCmp`
step, subtract and compare C pointers whose static element size the exporter supplies.
The guards below pin both directions of the contract on small C-dialect programs:

* the defined cases compute what C computes (stepping within an array and to one past its
  end, distances, ordering, equality with null and between distinct objects, writes and
  reads through a stepped pointer);
* every case the semantics must REFUSE is a hole, never a value: a step past one past the
  end or before the start, a byte pointer walking an `int` array (reinterpretation /
  `void*` laundering), an untagged object, two different objects for `-` and `<`, one past
  the end compared for equality with another object, a string's address, re-tagging an
  array with a different element size.

A failing guard fails the build (`Autoform.lean` imports this file).
-/

namespace Autoform.PtrModel
open Autoform.Core

/-- `(.lit (.int n))` -/
private abbrev i (n : Int) : Expr := .lit (.int n)
/-- `&a[0]` of the array object bound to `x`. -/
private abbrev base (x : String) : Expr := .irefIndex (.name x) (i 0)
/-- A fresh byte array of `n` elements. -/
private abbrev bytes (n : Int) : Expr := .tagElem (.boxArray (i n)) 1

private def body (name : String) (b : Stmt) : Func := { name := name, params := [], body := b }

private def ptrProg : Program :=
  { dialect := .cLike
  , funcs :=
    -- char a[4]; char *p = a + 3; return p - a;                          -- 3
    [ body "step"
        (.seq (.assign "a" (bytes 4))
        (.seq (.assign "p" (.ptrAdd (base "a") (i 3) 1))
              (.ret (.ptrDiff (.name "p") (base "a") 1))))
    -- char a[4]; return (a + 4) == (a + 2) + 2;   one past the end is a valid pointer -- 1
    , body "onePastEnd"
        (.seq (.assign "a" (bytes 4))
              (.ret (.ptrCmp "==" (.ptrAdd (base "a") (i 4) 1)
                                  (.ptrAdd (.ptrAdd (base "a") (i 2) 1) (i 2) 1) 1)))
    -- char a[4]; char *p = a + 1; *(p + 2) = 7; p[0] = 5; return a[3] * 10 + a[1];  -- 75
    , body "writeRead"
        (.seq (.assign "a" (bytes 4))
        (.seq (.assign "p" (.ptrAdd (base "a") (i 1) 1))
        (.seq (.setDerefIref (.ptrAdd (.name "p") (i 2) 1) (i 7))
        (.seq (.setDerefIref (.name "p") (i 5))
              (.ret (.binop "+" (.binop "*" (.derefIref (.ptrAdd (base "a") (i 3) 1)) (i 10))
                                (.derefIref (.ptrAdd (base "a") (i 1) 1))))))))
    -- char a[4]; return a + 1 < a + 3;                                     -- 1
    , body "order"
        (.seq (.assign "a" (bytes 4))
              (.ret (.ptrCmp "<" (.ptrAdd (base "a") (i 1) 1) (.ptrAdd (base "a") (i 3) 1) 1)))
    -- char a[4], b[4]; return a == b;   distinct objects, neither one past the end -- 0
    , body "eqDistinct"
        (.seq (.assign "a" (bytes 4))
        (.seq (.assign "b" (bytes 4))
              (.ret (.ptrCmp "==" (base "a") (base "b") 1))))
    -- char a[4]; return a == NULL;  NULL == NULL                           -- 0, 1
    , body "eqNull" (.seq (.assign "a" (bytes 4)) (.ret (.ptrCmp "==" (base "a") (.lit .unit) 1)))
    , body "nullNull" (.ret (.ptrCmp "==" (.lit .unit) (.lit .unit) 1))
    -- MUST REFUSE --------------------------------------------------------------------
    -- char a[4]; a + 5   (more than one past the end)
    , body "pastEnd" (.seq (.assign "a" (bytes 4)) (.ret (.ptrAdd (base "a") (i 5) 1)))
    -- char a[4]; a - 1
    , body "beforeStart" (.seq (.assign "a" (bytes 4)) (.ret (.ptrAdd (base "a") (i (-1)) 1)))
    -- int x[4]; char *c = (char *)(void *)x; c + 1   (byte pointer walking an int array)
    , body "laundering"
        (.seq (.assign "x" (.tagElem (.boxArray (i 4)) 4))
              (.ret (.ptrAdd (base "x") (i 1) 1)))
    -- an object nobody tagged (e.g. from an unmodelled allocator): no step
    , body "untagged"
        (.seq (.assign "u" (.boxArray (i 4)))
              (.ret (.ptrAdd (base "u") (i 1) 1)))
    -- char a[4], b[4]; a - b   and   a < b
    , body "diffCross"
        (.seq (.assign "a" (bytes 4)) (.seq (.assign "b" (bytes 4))
              (.ret (.ptrDiff (base "a") (base "b") 1))))
    , body "orderCross"
        (.seq (.assign "a" (bytes 4)) (.seq (.assign "b" (bytes 4))
              (.ret (.ptrCmp "<" (base "a") (base "b") 1))))
    -- char a[4], b[4]; a + 4 == b   (C allows one past the end to equal the next object)
    , body "endVsOther"
        (.seq (.assign "a" (bytes 4)) (.seq (.assign "b" (bytes 4))
              (.ret (.ptrCmp "==" (.ptrAdd (base "a") (i 4) 1) (base "b") 1))))
    -- a string's address is not modelled
    , body "strStep" (.ret (.ptrAdd (.lit (.str "abc")) (i 1) 1))
    , body "strEq" (.seq (.assign "a" (bytes 4)) (.ret (.ptrCmp "==" (.lit (.str "abc")) (base "a") 1)))
    -- re-tagging an array with a different element size
    , body "retag" (.ret (.tagElem (.tagElem (.boxArray (i 2)) 1) 4))
    , body "retagSame" (.seq (.assign "a" (.tagElem (.tagElem (.boxArray (i 2)) 1) 1))
                             (.ret (.ptrDiff (.ptrAdd (base "a") (i 2) 1) (base "a") 1))) ] }

private def run (f : String) : EResult := runFunc ptrProg 400 f []

#guard match run "step" with | .val (.int 3) => true | _ => false
#guard match run "onePastEnd" with | .val (.bool true) => true | _ => false
#guard match run "writeRead" with | .val (.int 75) => true | _ => false
#guard match run "order" with | .val (.bool true) => true | _ => false
#guard match run "eqDistinct" with | .val (.bool false) => true | _ => false
#guard match run "eqNull" with | .val (.bool false) => true | _ => false
#guard match run "nullNull" with | .val (.bool true) => true | _ => false
#guard match run "pastEnd" with | .hole "ptrAdd:out-of-range" => true | _ => false
#guard match run "beforeStart" with | .hole "ptrAdd:out-of-range" => true | _ => false
#guard match run "laundering" with | .hole "ptrAdd:elem-mismatch" => true | _ => false
#guard match run "untagged" with | .hole "ptrAdd:elem-mismatch" => true | _ => false
#guard match run "diffCross" with | .hole "ptrDiff:cross-object" => true | _ => false
#guard match run "orderCross" with | .hole "ptrCmp:cross-object" => true | _ => false
#guard match run "endVsOther" with | .hole "ptrCmp:undecided-equality" => true | _ => false
#guard match run "strStep" with | .hole "ptrAdd:string" => true | _ => false
#guard match run "strEq" with | .hole "ptrCmp:undecided-equality" => true | _ => false
#guard match run "retag" with | .hole "tagElem:conflict" => true | _ => false
#guard match run "retagSame" with | .val (.int 2) => true | _ => false

end Autoform.PtrModel
