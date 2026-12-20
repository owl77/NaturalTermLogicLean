import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Pairwise
import Init.Data.ToString.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Basic

-- These are just a few preliminary sketches relating to weaver theory. Needs to be cleaned up and simplified.  
/-! # MyModule -/

def toFun (l : List (Finset ℕ)) : (Fin l.length  → Finset ℕ) :=
fun x => if x < l.length then l[x]!  else ∅


def IsDisjointFamily (F : Fin n → Finset ℕ) : Prop :=
  Pairwise (fun i j =>  Disjoint (F i) (F j) )


def FinSetUnion (s : List (Finset ℕ)) : Finset ℕ :=
 match s with
  | x::w => x ∪ FinSetUnion w
  |_ => ∅

def FinSetDisjoint (s : List (Finset ℕ)) : Bool :=
 match s with
  | [] => true
  | x :: w => if (FinSetDisjoint w) then w.Forall (fun s => s ∩ x = ∅) else false


#eval FinSetDisjoint [{1,2}, {2,4}]


def FinSetDisjoint2 (s : List (Finset ℕ)) : Prop :=
 match s with
  | [] => true
  | x :: w =>  FinSetDisjoint2 w ∧  w.Forall (fun s => s ∩ x = ∅)


theorem foo1: FinSetDisjoint2 [{1,2}, {3,4}] := by
   unfold FinSetDisjoint2
   simp
   unfold FinSetDisjoint2
   simp
   unfold FinSetDisjoint2
   rfl


#check foo1


def IsWeaver (w : List (Finset ℕ)) : Bool :=
 FinSetDisjoint w ∧ FinSetUnion w = Finset.range (FinSetUnion w).card

#eval IsWeaver [{0,1}, {2,3}]


def IsWeaver2 (w : List (Finset ℕ)) : Prop :=
 FinSetDisjoint2 w ∧ FinSetUnion w = Finset.range (FinSetUnion w).card

theorem foo2 :  IsWeaver2 [{0,1}, {2,3}] := by
  simp[IsWeaver2]
  constructor
  apply foo1
  simp[FinSetUnion]
  ext x
  simp
  omega

/-
theorem th : ∀ (l : List (Finset ℕ)) (n : ℕ) , (IsWeaver2 l) ∧ n < (FinSetUnion l).card
→ ∃! (m : ℕ), m < l.length ∧ n ∈ l[m]! := by
 intro l n
 intro h
 obtain ⟨ h1, h2 ⟩ := h
 have h3 : n ∈ Finset.range (FinSetUnion l).card := by
  simp_all
 unfold IsWeaver2 at h1
 obtain ⟨ h4, h5 ⟩ := h1
 rw[← h5] at h3
 unfold FinSetUnion at h3
 induction l
 simp at h3
 simp at h3
 obtain h3 | h3 := h3
 use 0
 simp
 constructor
 exact h3
 intro m
 intro j
 intro k
 unfold FinSetDisjoint2 at h4
-/


def extend {n m : Nat} (f : Fin n → Fin m) (default : Nat) : Nat → Nat :=
  fun i => if h : i < n then (f ⟨i, h⟩).val else default


structure Weaver where
 dom : ℕ
 range : ℕ
 weaver : Fin dom → Fin range
 sur : ∀ (y : Fin range), ∃ (x : Fin dom), weaver x = y


def WeaverSharp (w : Weaver) : List ℕ :=
 let a:= List.range w.dom
 List.map (extend w.weaver 0) a


def exampl2 : Weaver where
 dom := 5
 range := 2
 weaver := fun x =>  if x < 3 then ⟨ 1, by omega ⟩ else ⟨ ↑0, by omega ⟩
 sur := by intro y
           cases y using Fin.cases ; use ⟨ 3, by omega ⟩ ; simp
           use ⟨ 0, by omega ⟩ ; simp; rename_i i
           cases i using Fin.cases ; simp_all; rename_i i; exact Fin.elim0 i


def getOplist (l : List (Option ℕ)) : (Option (List ℕ)) := match l with
  | x::q => (match x with
               | some n => (match getOplist q with
                            | some w => some (n :: w)
                            | _ => none)
               | _=> none)
  | [] => some []


def selectorLeq (l1 : List ℕ) (l2 : List ℕ) : Bool :=
 if l1.length ≠ l2.length then false else
  (match l1 with
   | x:: y =>  (match l2 with
                  | w:: z => x ≤ w ∧ selectorLeq y z
                  | _ => false)
   |_ => true)

inductive Term where
| primitive : String -> Nat → Term
| upsilon : Weaver -> Term -> Term
| pi : List Nat -> Term -> List Term -> Term
| and : Term -> Term -> Term
| neg : Term -> Term
| quant : Term -> Term


def valency (t : Term) : Option ℕ :=
 match t with
 | Term.primitive _ n => some n
 | Term.upsilon w s => (match valency s with
                        | some p => if (p = w.dom) then some (w.range) else none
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

def foo:= Term.primitive "S" 3

def goo:= Term.pi [2,2,0] foo [foo, foo, foo]

#eval valency goo

def NTLTerm := { t : Term //  (valency t).isSome }

def valency2 (t : NTLTerm) : ℕ :=  match (valency t.val) with
  | some n => n
  | _ => 0

#check valency2


def FinSetUnion2 (t : Type*) [DecidableEq t] (s : List (Finset t)) : Finset t :=
 match s with
  | x::w => x ∪ FinSetUnion2 t w
  |_ => ∅

def FinSetDisjoint3 (t : Type*) [DecidableEq t] (s : List (Finset t)) : Prop :=
 match s with
  | [] => true
  | x :: w =>  FinSetDisjoint3 t w ∧  w.Forall (fun s => s ∩ x = ∅)

structure plectum (t : Type*) [DecidableEq t] where
  domain : List t
  plect : List (Finset t)
  disj : FinSetDisjoint3 t plect
  union : FinSetUnion2 t plect = domain.toFinset

def woo : plectum ℕ := { domain := [1,2], plect := [{1,2}], disj := by unfold FinSetDisjoint3;simp; unfold FinSetDisjoint3; rfl, union:= by unfold FinSetUnion2; simp ; unfold FinSetUnion2;simp}
#check woo

def exten [Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2) : t1 → t2
:= fun x => l2.getD (l1.idxOf x) default


#check List.getD
#check List.idxOf
#check List.Nodup.getElem_inj_iff
#check List.getD_eq_getElem
#check List.idxOf_inj
#check List.getElem_mem


theorem ext1 : ∀ (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2)(_ : l1.length = l2.length)(a b: t1)(_ : l1.Nodup)(d2 : l2.Nodup),
a ∈ l1 ∧ b ∈ l1 → (exten l1 l2) a = (exten l1 l2) b → a = b := by
  intro t1 t2 i1 i2 i3 l1 l2 eq a b d1 d2 p q
  obtain ⟨ p1, p2 ⟩ := p
  let p1old := p1
  rw[← List.idxOf_lt_length_iff] at p1
  rw[← List.idxOf_lt_length_iff] at p2
  unfold exten at q
  rw[eq] at p1 p2
  apply List.getD_eq_getElem l2 default at p1
  apply List.getD_eq_getElem l2 default at p2
  rw[p1] at q
  rw[p2] at q
  rw[List.Nodup.getElem_inj_iff d2] at q
  rw[List.idxOf_inj p1old] at q
  assumption


#check ext1
#check List.idxOf_lt_length_iff
#check List.get_mem
#check List.getD_getElem?


theorem getD_of_lt (l : List α) (n : Nat) (d : α)
    (h : n < l.length) :
    l.getD n d = l[n] := by
  simp [List.getD_getElem?, h]


def exten2 (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup)
: { x : t1 // x ∈ l1} → { y : t2 // y ∈ l2} :=
 fun ⟨ x, h ⟩ => ⟨ exten l1 l2 x, by rename_i x; unfold exten; rw[← List.idxOf_lt_length_iff] at h; rw[eq] at h;rw[getD_of_lt l2 (List.idxOf x l1) default]; let i: Fin l2.length := ⟨ List.idxOf x l1, h ⟩; apply List.get_mem l2 i; assumption⟩


 #check exten2

theorem injW : forall (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup), Function.Injective (exten2 t1 t2 l1 l2 eq d1 d2) := by
 unfold Function.Injective
 simp
 intro t1 t2 i1 d1 d2 l1 l2 eq nd1 nd2 a c1 b c2
 unfold exten2
 simp_all
 apply ext1 t1 t2 l1 l2 eq a b nd1 nd2 ⟨ c1, c2⟩

#check injW
#check Finset.image
#check List.mem_toFinset
#check List.mem_toFinset

def listAttach {t : Type*} [DecidableEq t] (L : List t) :
    Finset {x : t // x ∈ L} :=
  (L.toFinset.attach).map
    { toFun := fun x => ⟨x.val, by
        exact (List.mem_toFinset).mp x.property⟩
      inj' := by
        intro a b h
        apply Subtype.ext
        simp at h
        rw[h] }

 theorem getAttach : ∀ (t : Type*)[DecidableEq t](L : List t)( a : t) (p: a ∈ L),   ⟨ a, p⟩   ∈  (listAttach L) := by
   intro t
   intro i
   intro L
   intro a
   intro p
   unfold listAttach
   simp
   use a
   use p
   rfl




theorem epiW : forall (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup), ∀ (y : { x : t2 // x ∈  l2}), ∃ (x : { x : t1 // x ∈ l1}), (exten2 t1 t2 l1 l2 eq d1 d2) x = y := by
 intro t1 t2 i d1 d2 l1 l2 eq d1 d2  y
 unfold exten2
 simp_all
 unfold exten
 simp_all
 obtain ⟨ y1, y2⟩ := y
 rw[← List.idxOf_lt_length_iff] at y2
 rw[← eq] at y2
 use l1[List.idxOf y1 l2]
 let y3 : Fin l1.length := ⟨ List.idxOf y1 l2, y2 ⟩
 apply List.get_mem l1 at y3
 rename_i y3 u
 use y3
 simp_all

#check epiW





theorem extWhole : forall (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup), (Finset.image (exten2 t1 t2 l1 l2 eq d1 d2) (listAttach l1)).image Subtype.val = l2.toFinset := by
 intro t1 t2 i d1 d2 l1 l2 eq d1 d2
 ext a
 constructor
 intro p
 simp_all
 obtain ⟨ x, xh⟩ := p
 assumption
 intro p
 simp_all
 rw[ ← List.idxOf_lt_length_iff] at p
 rw [← eq] at p
 use l1[List.idxOf a l2]
 let p2 : Fin l1.length := ⟨ List.idxOf a l2, p ⟩
 apply List.get_mem l1 at p2
 use p2
 constructor
 unfold listAttach
 simp_all
 rename_i p2 q2
 use l1.get q2
 use p2
 simp_all
 rfl
 unfold exten2
 simp_all
 unfold exten
 simp_all

#check extWhole


theorem extWhole2 : forall (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup), (Finset.image (exten2 t1 t2 l1 l2 eq d1 d2) (listAttach l1)) = listAttach l2 := by
 intro t1 t2 i d1 d2 l1 l2 eq d1 d2
 ext a
 constructor
 intro p
 have help3:= getAttach t2 l2 a.val a.property
 assumption
 intro p
 have help:= epiW t1 t2 l1 l2 eq d1 d2 a
 obtain ⟨ x, xh ⟩ := help
 have help2:= getAttach t1 l1 x.val x.property
 unfold Finset.image
 simp
 use x.val
 use x.property



#check List.nodup_cons
#check List.Nodup.getElem_inj_iff

theorem w : ∀ (n m : ℕ) (t : Type) [DecidableEq t][Inhabited t] (l : List t)(hi: n < l.length) (hj : m < l.length) ,l.Nodup → (n = m ↔  l[n] = l[m]) := by
 intro n m t d e l hi hj p ; symm; apply List.Nodup.getElem_inj_iff; assumption



-- def shift  [Inhabited t2][DecidableEq t1][DecidableEq t2](df : t2)(l : List t2) (w : plectum t1): plectum t2 :=
 --  { domain := l, plect := (w.plect).map ( fun s => s.image (exten (w.domain) l df)) ,      }


def listUnion {α : Type*} [DecidableEq α] (l : List (Finset α)) : Finset α :=
  l.foldr (· ∪ ·) ∅

structure plectum2 (t : Type*) [DecidableEq t] where
  domain : List t
  plect : List (Finset t)
  disj : plect.Pairwise Disjoint
  union : listUnion plect = domain.toFinset

theorem foo3 : ∀ {α : Type*}[DecidableEq α](l : List (Finset α))( x : α), x ∈ listUnion l → ∃ e ∈ l, x ∈ e := by
 intro α d l x p; induction l; simp[listUnion] at p; simp[listUnion] at p; obtain h | h := p
 rename_i tail_ih; rename_i tail; rename_i head; use head; simp; assumption;  rename_i tail_ih; rename_i tail;
 rename_i head; simp[listUnion] at tail_ih; apply tail_ih at h; obtain ⟨ e, eh⟩ := h; use e; simp; tauto;

#check Option.isSome_iff_exists
#check List.findIdx?_isSome
#check List.any_eq_true

theorem  idxExists {α: Type*}(l : List (Finset α))(p : (Finset α) → Prop)[DecidablePred p] (h: ∃ e ∈ l, p e) : (List.findIdx? (fun b ↦ decide (p b)) l).isSome = true := by
 rw[List.findIdx?_isSome]
 rw[List.any_eq_true]
 simp_all

def getIndex {α: Type*}(l : List (Finset α))(p : (Finset α) → Prop)[DecidablePred p] (h: ∃ e ∈ l, p e) : ℕ :=
 (l.findIdx? p).get (idxExists l p h)

 #check getIndex

 structure plectum3 (t : Type*) [DecidableEq t] where
  domain : List t
  dup : domain.Nodup
  plect : List (Finset { x : t // x ∈ domain})
  disj : plect.Pairwise Disjoint
  union : (listUnion plect) = listAttach domain


theorem Finset.disjoint_image_of_injective
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f)
    (s t : Finset α)
    (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left] at h ⊢
  intro y hy1 hy2
  obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨x2, hx2, hfx⟩ := Finset.mem_image.mp hy2
  apply h hx1
  apply hf hfx ▸ hx2

#check List.Pairwise.imp_of_mem
#check List.pairwise_cons

theorem pairwise_disjoint_image
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f)
    (l : List (Finset α))
    (h : l.Pairwise Disjoint) :
    (l.map (fun s => s.image f)).Pairwise Disjoint := by
  induction l
  simp_all
  rw[List.pairwise_cons] at h
  obtain ⟨h1, h2⟩ := h
  rename_i tail_ih
  apply tail_ih at h2
  rename_i tail
  rename_i head
  have help : ∀ b ∈ tail, Disjoint (head.image f) (b.image f) := by
     intro b j
     apply Finset.disjoint_image_of_injective f hf head b
     apply h1 b
     assumption
  -- have help2 := And.intro help h2
  simp_all

#check pairwise_disjoint_image
#check injW

theorem th4 :  ∀ (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2]
 (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup)
 (plect : List (Finset { x : t1 // x ∈ l1})) ( disj : plect.Pairwise Disjoint) ,
 (plect.map (fun s => s.image (exten2 t1 t2 l1 l2 eq d1 d2))).Pairwise Disjoint := by
  intro t1 t2 _ _ _ l1 l2 eq d1 d2 h
  apply pairwise_disjoint_image (exten2 t1 t2 l1 l2 eq d1 d2)
  apply injW t1 t2 l1 l2 eq d1 d2

#check th4

-- theorem th5:  ∀ (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2]
-- (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup)
-- (plect : List (Finset { x : t1 // x ∈ l1})) ( union : (listUnion plect).image Subtype.val = l1.toFinset) ,
-- (listUnion (plect.map (fun s => s.image (exten2 t1 t2 l1 l2 eq d1 d2)))).image Subtype.val = l2.toFinset:= by
--  intro t1 t2 _ _ _ l1 l2 eq d1 d2 pl h




 theorem image_list_union
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (L : List (Finset α)) :
    (L.map (Finset.image f)).foldr (· ∪ · )  ∅ =
      Finset.image f (listUnion L) := by
      induction L
      simp_all
      unfold listUnion
      simp_all
      simp_all
      unfold listUnion
      rename_i tail_ih ; rename_i tail ; rename_i head
      simp_all
      unfold listUnion at tail_ih
      symm
      apply Finset.image_union

#check image_list_union

#check exten2

theorem image_list_union2
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (L : List (Finset α)) :
     listUnion (L.map (fun s => s.image f)) =
      Finset.image f (listUnion L) := by
      induction L
      simp_all
      unfold listUnion
      simp_all
      simp_all
      unfold listUnion
      rename_i tail_ih ; rename_i tail ; rename_i head
      simp_all
      unfold listUnion at tail_ih
      symm
      simp_all
      apply Finset.image_union




def shift [DecidableEq t1][DecidableEq t2][Inhabited t2](w : plectum3 t1)(l2 : List t2)(nd : l2.Nodup)(eq : w.domain.length = l2.length): plectum3 t2:=
  {domain := l2, dup := nd, plect:= w.plect.map (fun s => s.image (exten2 t1 t2 w.domain l2 eq w.dup nd)), disj:= th4 t1 t2 w.domain l2 eq w.dup nd w.plect w.disj, union:= by have g:= w.union; rw[image_list_union2 (exten2 t1 t2 w.domain l2 eq w.dup nd) w.plect]; rw[w.union]; apply extWhole2 t1 t2 w.domain l2 eq w.dup nd        }

#check shift
