import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Pairwise
import Init.Data.ToString.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Basic

-- These are just a few preliminary sketches relating to weaver theory and the definition of
-- NTL terms. The goal is to formalize and check the paper
-- Natural Term Logic https://arxiv.org/abs/2401.01668 by Clarence Lewis Protin (2026)

/-! # MyModule -/


def extend {n m : Nat} (f : Fin n → Fin m) (default : Nat) : Nat → Nat :=
  fun i => if h : i < n then (f ⟨i, h⟩).val else default



def getOplist [DecidableEq t] (l : List (Option t)) : (Option (List t)) := match l with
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


def exten [Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2) : t1 → t2
:= fun x => l2.getD (l1.idxOf x) default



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


theorem getD_of_lt (l : List α) (n : Nat) (d : α)
    (h : n < l.length) :
    l.getD n d = l[n] := by
  simp [List.getD_getElem?, h]


def exten2 (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup)
: { x : t1 // x ∈ l1} → { y : t2 // y ∈ l2} :=
 fun ⟨ x, h ⟩ => ⟨ exten l1 l2 x, by rename_i x; unfold exten; rw[← List.idxOf_lt_length_iff] at h; rw[eq] at h;rw[getD_of_lt l2 (List.idxOf x l1) default]; let i: Fin l2.length := ⟨ List.idxOf x l1, h ⟩; apply List.get_mem l2 i; assumption⟩



theorem getAttach2 : ∀ (t : Type*) [DecidableEq t] (L : List t) ( a : t) (p : a ∈ L),
   a   ∈  L.toFinset  := by
   intro t dec L a p
   rw[← List.mem_toFinset] at p
   exact p

theorem extWhole3 : forall (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup), (Finset.image (exten l1 l2) (l1.toFinset)) = l2.toFinset := by
 intro t1 t2 inh dec1 dec2 l1 l2  eq d1 d2
 ext a
 constructor
 intro p
 rw[Finset.mem_image] at p
 obtain ⟨ x, xh, xh2  ⟩ := p
 simp at xh
 simp
 let y := (exten2 t1 t2 l1 l2 eq d1 d2 ⟨x , xh⟩).property
 unfold exten2 at y
 simp at y
 rw [xh2] at y
 assumption
 intro p
 simp at p
 rw [Finset.mem_image]
 let pold:= p
 rw[← List.idxOf_lt_length_iff] at p
 rw [← eq] at p
 use l1[List.idxOf a l2]
 constructor
 simp
 unfold exten
 simp_all


theorem w : ∀ (n m : ℕ) (t : Type) [DecidableEq t][Inhabited t] (l : List t)(hi: n < l.length) (hj : m < l.length) ,l.Nodup → (n = m ↔  l[n] = l[m]) := by
 intro n m t d e l hi hj p ; symm; apply List.Nodup.getElem_inj_iff; assumption


def listUnion {α : Type*} [DecidableEq α] (l : List (Finset α)) : Finset α :=
  l.foldr (· ∪ ·) ∅


def listUnionSet {α : Type*} [DecidableEq α] (l : Finset (Finset α)) : Finset α :=
  l.biUnion id



theorem unionToExists : ∀ {α : Type*}[DecidableEq α](l : List (Finset α))( x : α), x ∈ listUnion l → ∃ e ∈ l, x ∈ e := by
 intro α d l x p; induction l; simp[listUnion] at p; simp[listUnion] at p; obtain h | h := p
 rename_i tail_ih; rename_i tail; rename_i head; use head; simp; assumption;  rename_i tail_ih; rename_i tail;
 rename_i head; simp[listUnion] at tail_ih; apply tail_ih at h; obtain ⟨ e, eh⟩ := h; use e; simp; tauto;

theorem unionToExists2 : ∀ {α : Type*}[DecidableEq α](l : List (Finset α))( x : α),  (∃ e ∈ l, x ∈ e) → x ∈ listUnion l:= by
  intro t inst l x h ; obtain ⟨ e, eh, eh2 ⟩ := h; induction l; simp_all; rename_i tail_ih
  rename_i tail; rename_i head; rw[List.mem_cons] at eh;obtain h | h := eh; unfold listUnion
  simp; left; rw[h] at eh2; assumption; apply tail_ih at h; unfold listUnion; simp; right; unfold listUnion at h;assumption


theorem  idxExists {α : Type*} (l : List (Finset α)) (p : (Finset α) → Prop) [DecidablePred p] (h : ∃ e ∈ l, p e) : (List.findIdx? (fun b ↦ decide (p b)) l).isSome = true := by
 rw[List.findIdx?_isSome]
 rw[List.any_eq_true]
 simp_all

def getIndex {α : Type*} (l : List (Finset α)) (p : (Finset α) → Prop) [DecidablePred p] (h : ∃ e ∈ l, p e) : ℕ :=
 (l.findIdx? p).get (idxExists l p h)


structure weaver (t : Type*) [DecidableEq t] where
  domain : List t
  dup : domain.Nodup
  plect : List (Finset t)
  disj : plect.Pairwise Disjoint
  union : (listUnion plect) = domain.toFinset

structure weaver2 (t : Type*)[DecidableEq t] where
 weaver : weaver t
 nonempty: ∀ s ∈  weaver.plect, ¬s = ∅


def indexW [DecidableEq t](w : weaver t): ℕ × ℕ := (w.domain.length, w.plect.length)

theorem dupList [DecidableEq t]: ∀ (l : List (Finset t)), (∀ s ∈ l, ¬s = ∅) ∧ l.Pairwise Disjoint →  l.Nodup:= by
 intro l
 induction l
 intro
 rename_i a
 obtain ⟨ a1, a2⟩ := a
 simp_all
 rename_i inst head tail tail_ih
 intro h
 obtain ⟨h1, h2⟩ := h
 rw[List.pairwise_iff] at h2
 obtain h2 | h2 := h2
 rw[h2]
 simp
 obtain ⟨ a', ah1, ah2, ah3, ah4 ⟩ := h2
 obtain ⟨ p1, p2 ⟩ := List.cons.inj ah4
 rw[← p2] at ah3
 rw[← p1] at ah2
 rw[← p2] at ah2
 have help: ∀ s ∈ tail, ¬s = ∅:= by intro s hp; let u:= List.mem_cons_of_mem head hp;specialize h1 s ; apply h1 at u;assumption
 let prem:=  And.intro help  ah3
 apply tail_ih at prem
 rw[List.nodup_iff_pairwise_ne]
 simp
 constructor
 intro a'
 specialize ah2 a'
 intro o
 apply ah2 at o
 intro abs
 rw[← abs] at o
 rw[disjoint_self] at o
 simp at o
 specialize h1 head
 simp at h1
 rw[o] at h1
 simp at h1
 rw[← List.nodup_iff_pairwise_ne]
 assumption

-- Now for an example of a weaver over ℕ

theorem test2 : ([1,2,3,4] : List ℕ).Nodup:= by
  decide
theorem test3 : ([{1,2}, {3,4}]: List (Finset ℕ)).Pairwise Disjoint:= by
 decide

theorem test4 : ((listUnion ([{1,2}, {3,4}] : List (Finset ℕ)))  =
 List.toFinset [1 , 2 , 3 ,4]) := by
 decide

def exampleWeaver : weaver ℕ := { domain:= [1,2,3,4], dup:= test2, plect:=[{1,2} , {3,4}], disj:= test3, union := test4}


-- This function will be used to define composition

def flat [Decidable t] (big : List (Finset (Finset ℕ))) : List (Finset ℕ) :=
 big.map (fun b => listUnionSet b)



def presharp2  [DecidableEq t] (w : weaver t) (x : _) (h : x ∈ w.domain) : ℕ :=
  (getIndex w.plect (fun s => x  ∈ s)) (unionToExists w.plect  x (by apply getAttach2 t at h ;  rw [← w.union] at h; exact h))


def sharp2 [DecidableEq t] (w : weaver t) : List ℕ :=
(List.attach w.domain).map (fun s => presharp2 w s.val s.property)

-- #eval sharp2 exampleWeaver [0,0,1,1]


theorem th5 :  ∀ (t1 t2 : Type*) [Inhabited t2] [DecidableEq t1] [DecidableEq t2]
 (l1 : List t1) (l2 : List t2)(_ : l1.length = l2.length)(_ : l1.Nodup)(_ : l2.Nodup)
 (plect : List (Finset t1)) (_ : plect.Pairwise Disjoint)(_ : ∀ s ∈ plect, s ⊆ l1.toFinset) ,
 (plect.map (fun s => s.image (exten l1 l2))).Pairwise Disjoint := by
  intro t1 t2 inh dec1 dec2 l1 l2 eq nd1 nd2 plec disj sub
  rw[List.pairwise_iff_forall_sublist]
  intro a b hy
  rw[List.sublist_map_iff] at hy
  obtain ⟨ hy1, hy2 ⟩ := hy
  obtain ⟨ h1, h2 ⟩ := hy2
  symm at h2
  rw[List.map_eq_cons_iff] at h2
  simp at h2
  let disjold := disj
  rw[List.pairwise_iff_forall_sublist] at disj
  obtain ⟨ w1, w ⟩ := h2
  obtain ⟨ w2, v ⟩ := w
  obtain ⟨ v1, v2 ⟩ := v
  apply List.Pairwise.sublist h1 at disjold
  rw[v1] at disjold
  rw[List.pairwise_iff_forall_sublist] at disjold
  have help : [w1, w2].Sublist [w1, w2]:= by
   rfl
  apply disjold at help
  obtain ⟨ v3, v4 ⟩ := v2
  have w_1 : w1 ∈  hy1 := by rw[v1]; simp
  have w_2 : w2 ∈ hy1 := by rw[v1] ; simp
  let h1old := h1
  apply List.Sublist.mem w_1 at h1
  apply List.Sublist.mem w_2 at h1old
  let j1 := sub w1
  let j2 := sub w2
  apply j1 at h1
  apply j2 at h1old
  unfold Disjoint
  simp
  intro x o1 o2
  by_cases k : x = ∅
  exact k
  have t : ¬x = ∅ → x≠ ∅ := by intro foo; assumption
  apply t at k
  rw[Finset.ne_empty_iff_nonempty] at k
  obtain ⟨e⟩ := k
  rename_i h
  let e1:= Finset.mem_of_subset o1 h
  let e2:= Finset.mem_of_subset o2 h
  rw[← v3] at e1
  rw[← v4] at e2
  rw[Finset.mem_image] at e1
  rw[Finset.mem_image] at e2
  obtain ⟨ q, qh, qh2 ⟩ := e1
  obtain ⟨ z, zh, zh3 ⟩ := e2
  rw [← qh2] at zh3
  let f1:= Finset.mem_of_subset h1 qh
  let f2:= Finset.mem_of_subset h1old zh
  simp at f1
  simp at f2
  apply ext1 t1 t2 l1 l2 eq z q nd1 nd2 ⟨ f2,f1⟩  at zh3
  rw[zh3] at zh
  unfold Disjoint at help
  have m : {q} ⊆ w1 := by rw[Finset.subset_iff]; simp ; assumption
  have m2 : {q} ⊆ w2 := by rw[Finset.subset_iff]; simp ; assumption
  specialize help m
  apply help at m2
  simp at m2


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


theorem help_disj : ∀ [DecidableEq t] (L : List (Finset t))(s: Finset t)(h : s ∈ L), s ⊆ listUnion L:= by
 intro dec L s h; rw[Finset.subset_iff]; intro x j; let g:= And.intro j h
 have o: ∃ s ∈ L, x ∈ s:= by use s
 let w:= unionToExists2 L x; apply w at o; assumption

-- The most important operation on weavers

def shift2 [DecidableEq t1][DecidableEq t2][Inhabited t2](w : weaver t1)
(l2 : List t2)(nd : l2.Nodup)(eq : w.domain.length = l2.length): weaver t2:=
 {domain := l2, dup := nd , plect := w.plect.map (fun s => Finset.image  (exten w.domain l2) s),
  disj :=  th5 t1 t2 w.domain l2 eq w.dup nd w.plect w.disj (by let k:= help_disj w.plect; let k2:= w.union; rw[k2] at k; assumption)  ,  union := by have g := w.union;  rw[image_list_union2 (exten w.domain l2) w.plect]; rw[g]; apply extWhole3 t1 t2 w.domain l2 eq w.dup nd}


#check Finset.Nonempty.image

-- We now have the basis for defining sharp, shift and composition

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

