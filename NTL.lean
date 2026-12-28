import MyMathlibProject.weaver

/-! # -/

#check weaver

inductive NestedList (t : Type) where
| atom : t → NestedList t
| list : List (NestedList t) → NestedList t



inductive Term where
| primitive : String -> Nat → Term
| upsilon : weaver ℕ  -> Term -> Term
| pi : List Nat -> Term -> List Term -> Term
| and : Term -> Term -> Term
| neg : Term -> Term
| quant : Term -> Term


def valency (t : Term) : Option ℕ :=
 match t with
 | Term.primitive _ n => some n
 | Term.upsilon w s => (match valency s with
                        | some p => if (p = w.domain.length) then some (w.plect.length) else none
                        | _ => none)
 | Term.pi s t l => (match valency t with
                       | some n => if s.length =  n then let v := l.map (fun i => valency i)
                          (match getOplist v with
                            | some u => if selectorLeq s u then some s.sum else none
                            | _ => none) else none
                       | _ => none)
 |  Term.and t s => (match valency t with
                        | some n => (match valency s with
                                      |some m => some (n + m)
                                      | _ => none)
                        | _ => none)
 |  Term.neg t => valency t
 |  Term.quant t => (match valency t with
                     | some n => if n ≥ 1 then some ( n - 1 ) else none
                     | _ => none)


def NTLTerm := { t : Term //  (valency t).isSome }

def valency2 (t : NTLTerm) : ℕ :=  match (valency t.val) with
  | some n => n
  | _ => 0

