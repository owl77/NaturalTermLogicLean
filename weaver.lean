import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Pairwise
import Init.Data.ToString.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Nodup

-- This module contains weaver theory.
-- This is part of a project to formalize and check the paper
-- Natural Term Logic https://arxiv.org/abs/2401.01668 by Clarence Lewis Protin (2026)



/-! # Weaver -/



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

theorem exten_id [DecidableEq t][Inhabited t] : ∀ (l : List t) , ∀ x ∈ l, (exten l l) x = x := by
 intro l
 unfold exten
 simp_all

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
  simp [h]


def exten2 (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2] (l1 : List t1) (l2 : List t2)(eq : l1.length = l2.length)(d1 : l1.Nodup)(d2 : l2.Nodup)
: { x : t1 // x ∈ l1} → { y : t2 // y ∈ l2} :=
 fun ⟨ x, h ⟩ => ⟨ exten l1 l2 x, by rename_i x; unfold exten; rw[← List.idxOf_lt_length_iff] at h;
                                     rw[eq] at h;rw[getD_of_lt l2 (List.idxOf x l1) default]; let i: Fin l2.length := ⟨ List.idxOf x l1, h ⟩; apply List.get_mem l2 i; assumption⟩



theorem getAttach2 : ∀ (t : Type*) [DecidableEq t] (L : List t) ( a : t) (_ : a ∈ L),
   a   ∈  L.toFinset  := by
   intro t dec L a p
   rw[← List.mem_toFinset] at p
   exact p

theorem extWhole3 : forall (t1 t2 : Type*)[Inhabited t2] [DecidableEq t1] [DecidableEq t2]
 (l1 : List t1) (l2 : List t2)(_ : l1.length = l2.length)(_ : l1.Nodup)(_ : l2.Nodup),
  (Finset.image (exten l1 l2) (l1.toFinset)) = l2.toFinset := by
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


theorem w : ∀ (n m : ℕ) (t : Type) [DecidableEq t] [Inhabited t] (l : List t)
(hi: n < l.length) (hj : m < l.length) ,l.Nodup → (n = m ↔  l[n] = l[m]) := by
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
 (l.findIdx?   p).get (idxExists l p h)



structure weaver (t : Type*) [DecidableEq t] where
  domain : List t
  dup : domain.Nodup
  plect : List (Finset t)
  disj : plect.Pairwise Disjoint
  union : (listUnion plect) = domain.toFinset




def weaverS (t : Type*) [DecidableEq t]:= {w : weaver t //  ∀ s ∈  w.plect, ¬s = ∅}


theorem unionW [DecidableEq t] : ∀ (l : List t)(p : List (Finset t)),
(listUnion p) = l.toFinset → ∀ s ∈ p, s ⊆ l.toFinset:= by
 intro l p h s j
 rw[Finset.subset_iff]
 intro x g
 let w := And.intro g j
 have help: ∃ s ∈ p, x ∈ s:= by
  use s
 let help2:= (unionToExists2 p x) help
 rw[h] at help2
 assumption

-- weaver sum


theorem sumDup [DecidableEq t]: ∀(l1 l2 :List t) (nd1 : l1.Nodup) (nd2: l2.Nodup)
 (h : List.Disjoint l1 l2), (l1 ++ l2).Nodup:= by
  intro l1 l2 nd1 nd2 h
  rw[List.nodup_append]
  constructor
  assumption ; constructor; assumption ; unfold List.Disjoint at h;intro a ah b bh; intro; rename_i f; rw[f] at ah; specialize h ah; apply h at bh; assumption



theorem concatUnion [DecidableEq t] : ∀ (p1 p2 : List (Finset t)),
listUnion (p1 ++ p2) = listUnion p1 ∪ listUnion p2:= by
 intro p1 p2
 induction p1
 simp
 unfold listUnion
 simp
 rename_i inst head tail tail_h
 rw [List.cons_append]
 unfold listUnion
 rw [List.foldr_cons]
 unfold listUnion at tail_h
 rw [tail_h]
 simp




def sumW [DecidableEq t] (w1 w2 : weaver t) (h : List.Disjoint w1.domain w2.domain) : weaver t :=
  {domain := w1.domain ++ w2.domain, dup := sumDup w1.domain w2.domain w1.dup w2.dup h, plect:= w1.plect ++ w2.plect
   disj:= by rw[List.pairwise_append]; constructor; exact w1.disj; constructor; exact w2.disj
             intro d dh e eh ;let help1 := unionW w1.domain w1.plect w1.union; let help2:= unionW w2.domain w2.plect w2.union;specialize help1 d
             specialize help2 e; specialize help1 dh; specialize help2 eh
             unfold Disjoint; intro x h1 h2; simp; apply Finset.Subset.trans h1 at help1
             apply Finset.Subset.trans h2 at help2;unfold List.Disjoint at h; by_cases o : x = ∅
             assumption; simp at o; rcases o with ⟨ z⟩ ; rename_i h; rw[Finset.subset_iff] at help1 ; rw[Finset.subset_iff] at help2
             specialize help1 h; specialize help2 h; rename_i q; have help3 : z ∈ w1.domain.toFinset → z ∈ w1.domain:= by simp
             apply help3 at help1; have help4 : z ∈ w2.domain.toFinset → z ∈ w2.domain:= by simp
             apply help4 at help2; apply q at help1; apply help1 at help2; contradiction;
   union:= by  rw[concatUnion w1.plect w2.plect]; rw[w1.union]; rw[w2.union]; simp             }

#check List.pairwise_iff_forall_sublist
#check List.Pairwise.rel_head_tail
#check List.Pairwise.sublist
#check List.nodup_cons

def EmptyWeaver [DecidableEq t] : weaver t := {domain:= [], dup:= (by simp), plect := [], disj:= (by simp), union:= (by trivial)}

def indexConcat [DecidableEq t] (w : List (List t)) := w.foldr  (fun a => fun b => a ++ b) []

theorem foldDup [DecidableEq t] : ∀ (w : List (List t))(dup: ∀ s ∈ w, s.Nodup)(dis : w.Pairwise List.Disjoint), (indexConcat w).Nodup := by
 intro w s h
 induction w
 unfold indexConcat
 simp
 rename_i inst head tail tail_ih
 unfold indexConcat
 simp
 unfold indexConcat at tail_ih
 let olds:= s
 specialize s head
 simp at s
 have aux: ∀ x ∈ tail, x.Nodup:= (by intro x; intro l; have o: x ∈ head :: tail := (by simp; right; exact l); specialize olds x; apply olds at o; assumption); apply tail_ih at aux; rw[List.pairwise_cons] at h
 obtain ⟨ h1, h2⟩ := h
 apply aux at h2
 have aux2 : List.Disjoint head (List.foldr (fun a b => a ++ b) [] tail):= (by simp_all;unfold List.Disjoint; intro a g1 g2; rw[List.foldr_append_eq_append] at g2; simp at g2; obtain ⟨ f1,f2, f3⟩ := g2; specialize h1 f1; apply h1 at f2;unfold List.Disjoint at f2; apply f2 at g1; apply g1 at f3; assumption)
 -- have aux3 : ∀ s ∈ tail, s.Nodup := (by intro s h; have help : s ∈ head ::tail := (by simp; right; assumption); apply olds at help; assumption)
 -- apply tail_ih at aux3
 exact sumDup head (List.foldr (fun a b => a ++ b) [] tail) s h2 aux2

theorem foldDisj [DecidableEq t] : ∀ (w : List (List (Finset t))) (dis : ∀ s ∈ w, s.Pairwise Disjoint)(coh: w.Pairwise (fun l1 l2 => ∀ x ∈ l1, ∀ y ∈ l2, Disjoint x y)), ( w.flatten).Pairwise Disjoint := by
 intro w h1 h2
 let z:= And.intro h1 h2
 rw[←List.pairwise_flatten] at z
 assumption

theorem foldUnion [DecidableEq t] : ∀ (w : List (List (Finset t))),  listUnion  (w.flatten) = listUnion (w.map (fun a => listUnion a)) := by
  intro w
  ext x
  constructor
  intro h
  apply unionToExists w.flatten at h
  obtain ⟨ h1, h2, h3⟩ := h
  let help:= unionToExists2 (List.map (fun a => listUnion a) w)
  specialize help x
  rw[List.mem_flatten] at h2
  obtain ⟨ g1, g2, g3 ⟩ := h2
  have help : (listUnion g1 ∈ List.map (fun a => listUnion a) w) ∧ x ∈ listUnion g1:= (by rw[List.mem_map]; constructor; use g1;  have go : ∃ f ∈ g1, x ∈ f:= (by use h1); apply unionToExists2 g1 x at go; assumption )
  have help2 : ∃ h ∈ g1, x ∈ h:= (by use h1;)
  apply unionToExists2 g1 x at help2
  obtain ⟨ aux1, aux2 ⟩ := help
  have help3 : ∃ h ∈ List.map (fun a => listUnion a) w, x ∈ h := (by use listUnion g1)
  apply unionToExists2 (List.map (fun a => listUnion a) w ) x at help3
  assumption
  intro h
  apply unionToExists (List.map (fun a => listUnion a) w) x at h
  obtain ⟨e, eh, eh2⟩ := h
  rw[List.mem_map] at eh
  obtain ⟨ a, ah, ah2⟩ := eh
  rw[← ah2] at eh2
  apply unionToExists a x at eh2
  obtain ⟨ f,fh,fh1⟩ := eh2
  have help : ∃ a ∈ w, f ∈ a := (by use a)
  rw[← List.mem_flatten] at help
  have help2 : ∃ f ∈ w.flatten, x ∈ f := (by use f)
  apply unionToExists2 w.flatten x at help2
  assumption

theorem concatSing [DecidableEq t] : ∀ {L : List (List t)}{a :List t}{b :t}, a ∈ L → b ∈ a →  b ∈ indexConcat L := by
   intro L a b h1 h2
   unfold indexConcat
   induction L
   simp
   contradiction
   rename_i head tail tail_h
   rw[List.foldr_cons]
   simp_all
   obtain h1 | h1 := h1
   rw[h1] at h2
   left
   assumption
   apply tail_h at h1
   right
   assumption

#check concatSing

theorem concatSing2 [DecidableEq t] : ∀ {L : List (List t)}{b :t}, b ∈ indexConcat L → ∃ a ∈ L, b ∈ a := by
  intro L b h
  induction L
  simp_all
  contradiction
  rename_i head tail tail_h
  unfold indexConcat at h
  rw[List.foldr_cons] at h
  simp_all
  obtain h | h := h
  left ; assumption
  unfold indexConcat at tail_h
  apply tail_h at h
  obtain ⟨a,ah, ah2⟩ := h
  right
  use a


def SumWIndex [DecidableEq t](wlist : List (weaver t))(dis: (wlist.map (fun w => w.domain)).Pairwise List.Disjoint): weaver t:=
let doms := wlist.map (fun w => w.domain)
let pl := wlist.map (fun a => a.plect)
{domain := indexConcat doms, dup:= foldDup doms (by intro s h; rw[List.mem_map] at h; obtain ⟨ v,vh,vh1⟩ := h; let help:= v.dup;rw[vh1] at help; assumption) dis, plect:= pl.flatten,
 disj:= foldDisj pl (by intro s h; rw[List.mem_map] at h; obtain ⟨ v,vh1,vh2⟩ := h;let help:= v.disj; rw[vh2] at help; assumption)
  (by rw[List.pairwise_iff_forall_sublist]; intro a b h; let plU := pl.map (fun w => listUnion w);let domsS := doms.map (fun d => d.toFinset); apply List.Sublist.map (fun x => listUnion x) at h
      have help: List.Pairwise Disjoint (List.map (fun w => w.domain.toFinset) wlist):= (by rw[List.pairwise_map];rw[List.pairwise_iff_forall_sublist]; intro a b h; apply List.Sublist.map (fun x => x.domain) at h; let help2:= List.Pairwise.sublist h dis;simp at help2; unfold List.Disjoint at help2;unfold Disjoint; intro x; intro j1; intro j2; simp; by_cases d : x= ∅; assumption; simp at d; obtain ⟨u⟩ := d; rename_i o; let o2:= o;apply j1 at o; apply j2 at o2; have aux1: u ∈ a.domain := (by simp_all); have aux2: u ∈ b.domain := (by simp_all); apply help2 at aux1; apply aux1 at aux2; contradiction)
      intro x hx y hy
      have help2 : List.map (fun x => listUnion x.plect) wlist = List.map (fun x => x.domain.toFinset) wlist := (by simp_all; intro z zh ; apply z.union)
      have help3 : List.map (fun w => listUnion w) pl = List.map (fun w => listUnion w.plect) wlist := (by unfold pl;simp_all)
      rw[help3] at h;
      rw[help2] at h
      simp at h
      let help4:= List.Pairwise.sublist h help
      simp at help4
      unfold Disjoint
      intro x1 x1h x1h2
      simp_all
      by_cases c : x1 = ∅
      assumption
      simp at c
      obtain ⟨ aa ⟩ := c
      rename_i hh
      let hh2 := hh
      let aax:= x1h hh;
      let aay := x1h2 hh
      have aux1: ∃ x ∈ a, aa ∈ x := (by use x)
      have aux2: ∃ y ∈ b, aa ∈ y := (by use y)
      apply unionToExists2 at aux1
      apply unionToExists2 at aux2
      unfold Disjoint at help4
      have aux3 : {aa} ⊆ listUnion a := (by simp_all)
      have aux4 : {aa} ⊆ listUnion b := (by simp_all)
      apply help4 at aux3
      apply aux3 at aux4
      simp at aux4 ),
      union:= (by unfold pl doms; ext x; constructor; intro h;  simp_all; apply unionToExists at h; obtain ⟨e, eh1,eh2⟩ := h; rw[List.mem_flatten] at eh1; obtain ⟨ l, lh1,lh2⟩ := eh1; simp at lh1; obtain ⟨a, ah1,ah2⟩ := lh1; have aux1 : ∃ e ∈ l, x ∈ e := (by use e);apply unionToExists2 at aux1;rw[← ah2] at aux1; rw[a.union] at aux1; have aux2: x ∈ a.domain := (by simp_all);
                  have help: a.domain ∈ List.map (fun w => w.domain) wlist := (by rw[List.mem_map]; use a);apply concatSing help aux2;
                  intro h; simp_all ; apply unionToExists2; simp; apply concatSing2 at h; obtain ⟨a, ah1,ah2⟩ := h; simp_all; obtain ⟨e, eh1,eh2⟩ := ah1;
                  let aux := e.union; rw[← eh2] at ah2; have aux2: x ∈ e.domain.toFinset := (by simp_all); rw[← aux] at aux2;apply unionToExists at aux2;
                  obtain ⟨ e1, e1h, e1h2⟩ := aux2; use e1; constructor; use e; assumption)}




#check List.pairwise_append
#check List.pairwise_iff_get
#check List.mem_toFinset
#check List.mem_map
-- weaver restriction

def restrictW  [DecidableEq t](w : weaver t)( s : List t)(h : s.Sublist w.domain ): weaver t:=
 {domain := s,  dup := by let g:= w.dup ; exact h.nodup w.dup, plect := w.plect.map (fun x => x ∩ s.toFinset)
  disj:= by  let help:= w.disj
             have aux: ∀ a b, Disjoint a b → Disjoint (a ∩ s.toFinset) (b ∩ s.toFinset):=
             by intro a b h; have ob1: a ∩ s.toFinset ⊆ a:= by simp
                have ob2: b ∩ s.toFinset ⊆ b:= by simp
                let aux1:= h.mono_left ob1
                let aux2:= aux1.mono_right ob2
                assumption
             rw[List.pairwise_map]
             rw[List.pairwise_iff_get]
             rw[List.pairwise_iff_get] at help
             intro i j c
             specialize help i
             specialize help j
             apply help at c
             specialize aux (w.plect.get i)
             specialize aux (w.plect.get j)
             apply aux at c
             assumption , union:= by let help:= w.union; have aux:= congrArg (fun x => x ∩ s.toFinset) help;  have help2: s.toFinset ⊆ w.domain.toFinset:= by intro x xh; rw[List.mem_toFinset] at xh; let a2:= h.mem xh; rw[← List.mem_toFinset] at a2; assumption
                                     have aux2 : w.domain.toFinset ∩ s.toFinset = s.toFinset:= by rw[← Finset.inter_eq_right] at help2; assumption
                                     nth_rewrite 1 [← aux2]; simp_all; ext x; constructor
                                     intro j; let help3:= unionToExists (List.map (fun x => x ∩ s.toFinset) w.plect); apply help3  at j; obtain ⟨ e, eh⟩ := j; rw[List.mem_map] at eh
                                     obtain ⟨q, xh⟩ := eh; obtain ⟨r, rh1,rh2⟩ := q;rw[← rh2] at xh;simp at xh; obtain ⟨xh1, xh2⟩ := xh
                                     simp_all;intro j;   let help4 := unionToExists2 (List.map (fun x => x ∩ s.toFinset) w.plect); specialize help4 x; let help5:= help2 j; rw[←help] at help5; let help6:= unionToExists w.plect; specialize help6 x
                                     apply help6 at help5; obtain ⟨e, eh1, eh2⟩ := help5; let help7 := Finset.mem_inter.mpr ⟨ eh2,j⟩
                                     have help8 : ∃ f ∈ List.map (fun a => a ∩ s.toFinset) w.plect, x ∈ f:= by have help9: (e ∩ s.toFinset) ∈ List.map (fun a => a ∩ s.toFinset) w.plect ∧  x ∈ (e ∩ s.toFinset):= by  constructor; rw[List.mem_map]; use e; exact help7;
                                                                                                               use (e ∩ s.toFinset);
                                     apply help4 at help8; exact help8;   }


#check restrictW

def indexW [DecidableEq t] (w : weaver t) : ℕ × ℕ := (w.domain.length, w.plect.length)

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

def flat [DecidableEq t] (big : List (Finset (Finset t))) : List (Finset t) :=
 big.map (fun b => listUnionSet b)



def presharp2  [DecidableEq t] (w : weaver t) (x : _) (h : x ∈ w.domain) : ℕ :=
  (getIndex w.plect (fun s => x  ∈ s)) (unionToExists w.plect  x (by apply getAttach2 t at h ;  rw [← w.union] at h; exact h))


def sharp2 [DecidableEq t] (w : weaver t) : List ℕ :=
(List.attach w.domain).map (fun s => presharp2 w s.val s.property)

def sharp3 [DecidableEq t] (w : weaver t) : List (Finset t) :=
  (sharp2 w).map (fun n => (w.plect).getD n default)


def sharp2L [DecidableEq t][Inhabited t] (w : weaver t)(s : List t)(h : s.length = w.plect.length):=
 (sharp2 w).map (fun n => s.getD n default)

-- generating a weaver

def getWeaver_plec [DecidableEq t](L : List t)(nd : L.Nodup)(S : List t)(con : S.toFinset = L.toFinset): List (Finset  ℕ) :=
 L.map (fun s => (S.zipIdx.filterMap fun (x, i) => if x = s then some i else none).toFinset)

#check getWeaver_plec


-- prove that (sharp2 w).length = w.domain.length List.length_map is used

theorem sharpLength [DecidableEq t] :  ∀ (w : weaver t), (sharp2 w).length = w.domain.length:= by
  intro w
  unfold sharp2
  rw[List.length_map]
  simp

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

theorem shift_nonempty  [DecidableEq t1][DecidableEq t2][Inhabited t2] : ∀ (w : weaverS t1)
(l2 : List t2)(nd : l2.Nodup)(eq : w.val.domain.length = l2.length), ∀ t ∈  w.val.plect.map (fun s => Finset.image  (exten w.val.domain l2) s), t.Nonempty:= by
 intro w l2 nd eq t h
 let aux:= w.property
 simp at h
 obtain ⟨ a, ah ,ah2⟩ := h
 specialize aux a
 apply aux at ah
 simp_all
 let aux2:= ah.image (exten w.val.domain l2)
 rw[←ah2]
 assumption


theorem shiftSame [DecidableEq t][Inhabited t] : ∀ (w : weaver t),
 (shift2 w w.domain w.dup (by rfl)) = w := by
   intro w
   unfold shift2
   rcases w
   simp_all
   rename_i q1 q2 q3 q4 q5
   ext x
   constructor
   intro h
   rename_i q6
   simp_all
   obtain ⟨ t, th, th2 ⟩ := h
   rw[List.getElem?_eq_some_iff]
   rw[List.getElem?_eq_some_iff] at th
   obtain ⟨ r1,r2⟩ := th
   let aux := List.getElem_mem r1
   rw[r2] at aux
   have aux2 : Finset.image (exten q1 q1) t = t := (by ext u; constructor; intro hu;  simp at hu; obtain ⟨ c, ch,ch1⟩ := hu;
                                                       have help: ∃ t ∈ q3, c ∈ t := (by use t); apply unionToExists2 at help;
                                                       rw[q5] at help; have help2 : c ∈ q1 := (by simp_all);
                                                       let help3:= exten_id q1 c help2; rw[help3] at ch1; rw[ch1] at ch; assumption; intro h; simp; have help : ∃ t ∈ q3, u ∈ t:= (by use t);apply unionToExists2 at help; rw[q5] at help; have help2 : u ∈ q1:=(by simp_all); use u; constructor; assumption; exact exten_id q1 u help2)

   rw[aux2] at th2
   rw[th2] at r2
   use r1
   intro h
   rw[List.getElem?_eq_some_iff] at h
   rename_i a
   obtain ⟨s,s1,s2⟩:= h
   let aux := List.getElem_mem s
   rw[List.getElem?_eq_some_iff]
   simp
   use s
   ext u
   constructor
   intro h
   simp at h
   obtain ⟨ a,ah,ah1⟩ := h
   have aux : ∃ c ∈ q3, a ∈ c := (by use q3[x])
   apply unionToExists2 at aux
   rw[q5] at aux
   have aux2 : a ∈ q1 := (by simp_all)
   let aux3:= exten_id q1 a aux2
   rw[aux3] at ah1
   rw[ah1] at ah
   assumption
   intro h
   simp
   use u
   constructor;assumption
   have aux :  ∃ c ∈ q3, u ∈ c := (by use q3[x])
   apply unionToExists2 at aux
   rw[q5] at aux
   have aux2 : u ∈ q1 := (by simp_all)
   exact exten_id q1 u aux2


theorem pair_sublist_of_mem
    {α : Type*} [DecidableEq α]
    (L : List α) (a b : α)
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    [a, b].Sublist L ∨ [b, a].Sublist L := by
  induction L
  simp at ha
  rename_i inst head tail tail_h
  by_cases k : a = head
  subst a
  by_cases k2: head ∈ tail
  apply tail_h at k2
  rw[List.mem_cons] at hb
  obtain hb | hb  := hb
  simp_all
  apply k2 at hb
  obtain hb | hb := hb
  left
  apply List.Sublist.cons head
  assumption
  right
  apply List.Sublist.cons head
  assumption
  rw[List.mem_cons] at hb
  obtain hb | hb := hb
  simp_all
  have aux: [b].Sublist tail := by simp; assumption
  left
  apply List.Sublist.cons_cons  head
  assumption
  rw[List.mem_cons] at ha
  obtain ha | ha := ha
  simp_all
  let haold :=  ha
  apply tail_h at ha
  rw[List.mem_cons] at hb
  obtain hb | hb := hb
  have aux: [a].Sublist tail := by simp; assumption
  right
  rw[hb]
  let aux2:= List.Sublist.cons_cons head aux
  assumption
  apply ha at hb
  obtain hb | hb := hb
  left
  apply List.Sublist.cons head
  assumption
  right
  apply List.Sublist.cons head
  assumption

theorem th6 [DecidableEq t] : ∀ (L : List (Finset t)),(∀ e ∈ L, ¬ e = ∅) ∧ L.Pairwise Disjoint → L.Nodup:= by
 intro L
 intro g
 obtain ⟨ h1, h⟩ := g
 induction L
 simp_all
 rename_i inst head tail tail_ih
 rw [List.pairwise_cons] at h
 obtain ⟨h1, h2⟩ := h
 rw[List.nodup_cons]
 constructor
 intro k
 specialize h1 head
 apply h1 at k
 simp_all
 rename_i g1
 simp at g1
 simp at tail_ih
 obtain ⟨ g2, g3 ⟩ := g1
 apply tail_ih at g3
 apply g3 at h2
 assumption

#check List.length_map
#check List.Sublist.cons
#check List.Sublist.cons₂
#check List.Sublist.subset

theorem th7 [DecidableEq t] : ∀ (L : List (Finset t))(M : List (Finset (Finset t)))
 (coh : listUnion M = L.toFinset) (nd1 : L.Pairwise Disjoint)(nd2 : M.Pairwise Disjoint)
(ne1 : ∀ s ∈ L, s.Nonempty)(ne2 : ∀ s ∈ M, s.Nonempty), (flat M).Pairwise Disjoint := by
  intro L M coh nd1 nd2 ne1 ne2
  unfold flat
  unfold Disjoint
  simp
  rw[List.pairwise_iff_forall_sublist]
  intro a b
  intro h
  intro x
  intro h2
  intro h3
  by_cases k : x = ∅
  assumption
  simp at k
  rename_i b
  rcases k with ⟨a⟩ ; rename_i l
  rename_i c
  let aux1:= h2 l
  let aux2:= h3 l
  rw[List.pairwise_iff_forall_sublist] at nd2
  rw[List.pairwise_iff_forall_sublist] at nd1
  rw[List.sublist_map_iff] at h
  obtain ⟨ l, lh1, lh2⟩ := h
  rename_i o p
  symm at lh2
  rw[List.map_eq_cons_iff] at lh2
  obtain ⟨w, wh⟩ := lh2
  obtain ⟨ l, lh ⟩:= wh
  rename_i g
  obtain ⟨ lh1, lh2, lh3⟩ := lh
  rw[List.map_eq_cons_iff] at lh3
  obtain ⟨ v, vh⟩ := lh3
  rename_i gh1
  obtain ⟨ vh1, vh2, vh3, vh4⟩ := vh
  simp at vh4
  rw[vh4] at vh2
  rw[vh2] at lh1
  rw[lh1] at gh1
  let sub := gh1
  apply nd2 at gh1
  have help2 : ∀ w ∈ M, w ⊆ listUnion M := by intro w ; intro hyp; intro f; intro fh; let help3:= unionToExists2 M; specialize help3 f; let goo : ∃ w ∈ M, f ∈ w:= ⟨w, hyp, fh⟩; apply help3 at goo; assumption
  rw [coh] at help2
  rw [← vh3] at aux2
  rw [← lh2] at aux1
  unfold listUnionSet at aux1
  rw[Finset.mem_biUnion] at aux1
  unfold listUnionSet at aux2
  rw[Finset.mem_biUnion] at aux2
  simp at aux1
  simp at aux2
  obtain ⟨ wit1, wit11, wit12⟩ := aux1
  obtain ⟨ wit2, wit21, wit22⟩ := aux2
  by_cases s: wit1 = wit2
  rw[← s] at wit21
  unfold Disjoint at gh1
  obtain woo1 : {wit1} ⊆ w := by simp_all
  obtain woo2 : {wit1} ⊆ v := by simp_all
  let woo3:= gh1 woo1 woo2
  simp at woo3
  apply List.mem_of_cons_sublist at sub
  rename_i gh2
  apply List.Sublist.tail at gh2
  simp at gh2
  let hoo:= List.tail_sublist M
  let hoo2:=  List.Sublist.mem gh2 hoo
  apply help2 at sub
  apply help2 at hoo2
  let hoo3:= sub wit11
  let hoo4:= hoo2 wit21
  rw[List.mem_toFinset] at hoo3
  rw[List.mem_toFinset] at hoo4
  have important: [wit1,wit2].Sublist L ∨ [wit2,wit1].Sublist L:= by let hoo5:= pair_sublist_of_mem L wit1 wit2 hoo3 hoo4 s;assumption
  obtain important | important := important
  apply nd1 at important
  unfold Disjoint at important
  have f1 : ({a}: Finset t) ⊆ wit1 := by simp_all
  have f2 : ({a} :Finset t) ⊆ wit2 := by simp_all
  apply important at  f1
  apply f1 at f2
  simp at f2
  apply nd1 at important
  unfold Disjoint at important
  have f1 : ({a}: Finset t) ⊆ wit1 := by simp_all
  have f2 : ({a} :Finset t) ⊆ wit2 := by simp_all
  apply important at  f2
  apply f2 at f1
  simp at f1


theorem th8 [DecidableEq t] : ∀ (L : List (Finset t))(M : List (Finset (Finset t)))( l : List t)
 (coh1 : listUnion M = L.toFinset)(coh2: listUnion L = l.toFinset) (nd1 : L.Pairwise Disjoint)(nd2 : M.Pairwise Disjoint)
(ne1 : ∀ s ∈ L, s.Nonempty)(ne2 : ∀ s ∈ M, s.Nonempty), listUnion (flat M) = l.toFinset := by
  intro  L M l coh1 coh2 nd1 nd2 ne1 ne2
  ext x
  constructor
  intro h
  apply unionToExists (flat M) x at h
  obtain ⟨ y, yh1, yh2 ⟩ := h
  unfold flat at yh1
  rw[List.mem_map] at yh1
  obtain ⟨ z,zh1,zh2 ⟩ := yh1
  rw[← zh2] at yh2
  unfold listUnionSet at yh2
  rw[Finset.mem_biUnion] at yh2
  simp at yh2
  obtain ⟨a, ah1, ah2⟩ := yh2
  have aux1: ∃ z ∈ M, a ∈ z := by use z
  apply unionToExists2 M a at aux1
  rw[coh1] at aux1
  have aux2: a ∈ L := by rw[List.mem_toFinset] at aux1; assumption
  have aux3: ∃ a ∈ L, x ∈ a := by use a
  apply unionToExists2 L x at aux3
  rw[coh2] at aux3
  assumption
  intro h
  rw[← coh2] at h
  apply unionToExists L x at h
  obtain ⟨y, yh1, yh2⟩ := h
  rw[← List.mem_toFinset] at yh1
  rw[← coh1] at yh1
  apply unionToExists M y at yh1
  obtain ⟨z, zh1, zh2⟩ := yh1
  have aux4: ∃ y ∈ z, x ∈ y := by use y
  rw[← Finset.mem_biUnion] at aux4
  obtain aux5: x ∈ listUnionSet z := by exact aux4
  have aux6 : ∃ w ∈ (flat M), x ∈ w := by unfold flat; use listUnionSet z; constructor; rw[List.mem_map]; use z;  assumption
  apply unionToExists2 (flat M) x at aux6
  assumption

-- now we can finally define the composition of weavers

def compW [DecidableEq t1][DecidableEq t2][Inhabited t2](w1 : weaverS t1)(w2 :weaverS t2)(const: w2.val.domain.length = w1.val.plect.length): weaver t1 :=
 let precomp:= shift2   w2.val w1.val.plect (th6 w1.val.plect ⟨ w1.property, w1.val.disj  ⟩ ) const

{domain := w1.val.domain, dup:= w1.val.dup,
   plect := flat precomp.plect,
   disj:= th7  w1.val.plect  precomp.plect precomp.union w1.val.disj precomp.disj (by let aux:= w1.property;simp at aux; assumption) (by  intro s;intro h; unfold precomp at h; unfold shift2 at h; simp at h; obtain ⟨ a, ah, ah2⟩ := h ; let aux1:= w2.property; specialize aux1 a; apply aux1 at ah; rw[← ah2];rw[Finset.image_nonempty]; simp_all),
   union:= th8  precomp.domain  precomp.plect w1.val.domain precomp.union w1.val.union w1.val.disj precomp.disj (by let aux:= w1.property; simp at aux; assumption) (by intro s; intro h;unfold precomp at h; unfold shift2 at h; simp at h;  obtain ⟨ a, ah, ah2⟩  := h; let aux1:= w2.property; specialize aux1 a; apply aux1 at ah; rw[← ah2]; rw[Finset.image_nonempty]; simp_all)}

#check compW
#check List.idxOf_lt_length_of_mem
#check List.mem_iff_get

def compWS  [DecidableEq t1][DecidableEq t2][Inhabited t2](w1 : weaverS t1)(w2 :weaverS t2)(const: w2.val.domain.length = w1.val.plect.length): weaverS t1 :=
 ⟨ compW w1 w2 const, (by simp[compW]; let aux:= shift_nonempty  w2 w1.val.plect (th6   w1.val.plect (And.intro w1.property w1.val.disj) ) const; unfold shift2; simp[flat]; let help:= w2.property; let help2:= w2.val.union; intro a ah;simp[listUnionSet];specialize help a; let ahold:= ah; apply help at ah;simp at ah; rw[Finset.nonempty_def] at ah;obtain ⟨ x, xh⟩ := ah; have aux2 : ∃ a ∈ w2.val.plect, x ∈ a := (by use a); apply unionToExists2 at aux2; rw[help2] at aux2; use x;constructor; assumption; simp[exten]; have aux3:? x ∈ w2.val.domain := (by simp_all); let aux4:= w1.property; have help3:((w1.val).plect[List.idxOf x (w2.val).domain]?.getD default) ∈ (w1.val).plect := (by rw[List.getD_getElem?]; simp[← const]; let foo:= List.idxOf_lt_length_of_mem aux3;simp[foo]; ); apply aux4 at help3; simp at help3; assumption ) ⟩
-- division of sequences

def divisionS [DecidableEq t] (L : List t) (s : List ℕ) (h : s.sum = L.length) : List (List t) :=
  match s with
     | s0 :: st => (L.take s0) :: (divisionS (L.drop s0) st
      (by  rw[List.length_drop]; rw[← h]; simp))
     | [] => [[]]


#check divisionS

#eval divisionS [1,2,3,4,5] [3,2] (by decide)

theorem divRange [DecidableEq t]: ∀ (L : List t)(s : List ℕ )(h : s.sum = L.length)( h2: divisionS L s h ≠ []), (List.head (divisionS L s h) h2).Sublist L := by
 intro L s h h2
 induction s
 unfold divisionS
 simp
 rename_i head tail tail_ih
 unfold divisionS
 simp
 apply List.take_sublist

-- Need to prove that if L.Nodup then (divisionS L s h).Pairwise Disjoint so we can decompose weavers according to order partitions
theorem divRange2 [DecidableEq t] : ∀ (s : List ℕ) (L : List t)(h : s.sum = L.length),∀ u ∈ divisionS L s h, u.Sublist L:= by
 intro s
 induction  s
 intro L h u h2
 simp at h
 simp[divisionS] at h2
 simp_all
 rename_i head tail tail_ih
 intro L h u h2
 simp[divisionS] at h2
 obtain h2 | h2 := h2
 rw[h2]
 exact List.take_sublist head L
 specialize tail_ih (List.drop head L)
 rw[List.sum_cons] at h
 have help: L = L.take head ++ L.drop head:= (by rw[List.take_append_drop] )
 rw[help] at h
 rw[List.length_append] at h
 nth_rewrite 1  [List.length_take_of_le] at h
 have help2 : tail.sum = (List.drop head L).length := (by omega)
 specialize tail_ih help2
 apply tail_ih at h2
 let help3:= List.drop_sublist head L
 exact List.Sublist.trans h2 help3
 rename_i h3
 simp at h3
 omega

theorem divRange3 [DecidableEq t] :∀ (s : List ℕ) (L : List t)(h : s.sum = L.length)(nd : L.Nodup), (divisionS L s h).Pairwise List.Disjoint := by
  intro s
  induction s
  simp [divisionS]
  rename_i head tail tail_ih
  intro L h
  simp[divisionS]
  intro nd
  constructor
  intro a'
  intro ah'
  apply divRange2 at ah'
  simp[List.Disjoint]
  intro a
  intro ah
  intro c
  apply ah'.subset at c
  have help: List.Disjoint (List.take head L) (List.drop head L):= (by exact List.disjoint_take_drop nd (by rfl))
  unfold List.Disjoint at help
  apply help at ah
  apply ah at c
  assumption
  rw[List.sum_cons] at h
  specialize tail_ih (List.drop head L)
  have help2: L = L.take head ++ L.drop head:= (by rw[List.take_append_drop] )
  rw[help2] at h
  rw[List.length_append] at h
  nth_rewrite 1  [List.length_take_of_le] at h
  have help3 : tail.sum = (List.drop head L).length := (by omega)
  apply tail_ih at help3
  let help4:= List.drop_sublist head L
  apply List.Nodup.sublist help4 at nd
  apply help3 at nd
  assumption
  rename_i g
  simp at g
  omega


 -- #check Finset.Nonempty.image

-- We can now define the decomposition of a weaver relative to an order partition

theorem divRange4 [DecidableEq t] :∀ (s : List ℕ) (L : List t)(h : s.sum = L.length)(nd : L.Nodup), indexConcat (divisionS L s h) = L := by
 intro s
 induction s
 intro L h nd
 simp[divisionS]
 simp at h
 simp[indexConcat]
 symm  at h
 rw[List.length_eq_zero_iff] at h
 assumption
 rename_i head tail tail_ih
 intro L h nd
 simp[divisionS]
 specialize tail_ih (List.drop head L)
 simp at  h
 simp at tail_ih
 specialize tail_ih (by omega)
 let aux:= List.drop_sublist head L
 let aux2 := List.Nodup.sublist aux nd
 apply tail_ih at aux2
 unfold indexConcat
 simp
 unfold indexConcat at aux2
 rw[aux2]
 simp
#check SumWIndex


def RestrictWIndex [DecidableEq t](L : List t)(nd : L.Nodup)(w : weaver t)(d : w.domain = L)(s : List ℕ)(h : s.sum = L.length) : List (weaver t):=
 let P := (divisionS L s h).attach
 P.map (fun u => restrictW w u.val (by let aux:= divRange2 s L h u.val u.property;rw[d];assumption ))


def RestrictWSum  [DecidableEq t](L : List t)(nd : L.Nodup)(w : weaver t) (d : w.domain = L)(s : List ℕ) (h : s.sum = L.length) : weaver t:=
 let WL := RestrictWIndex L nd w d s h
 SumWIndex WL (by let aux:= divRange3 s L h nd;unfold WL;simp[RestrictWIndex];simp[restrictW];assumption)


theorem WSumDom [DecidableEq t] : ∀(L : List t)(nd : L.Nodup)(w : weaver t) (d : w.domain = L)(s : List ℕ) (h : s.sum = L.length),
 (RestrictWSum L nd w d s h).domain = w.domain := by
  intro L nd w d s h
  simp[RestrictWSum]
  simp[RestrictWIndex]; simp[SumWIndex]
  simp_all
  simp[restrictW]
  exact divRange4 s L h nd


theorem nodup_map_singleton {L : List α} (h : L.Nodup) :
    (L.map fun x => ({x} : Finset α)).Pairwise Disjoint := by
  induction L with
  | nil =>
      simp
  | cons a L ih =>
      simp only [List.nodup_cons] at h
      rcases h with ⟨ha, hL⟩
      simp only [List.map_cons, List.pairwise_cons]
      constructor
      · intro b hb
        simp only [Finset.disjoint_singleton_left]
        simp at hb
        obtain ⟨f, fh⟩ := hb
        intro
        rename_i t
        obtain ⟨ fh1,fh2⟩ := fh
        rw[← fh2] at t;
        simp at t
        rw[t] at ha
        contradiction
        -- Ne.symm (ha b hb)
      · exact ih hL


def IdWeaver [DecidableEq t] (L: List t )( nd : L.Nodup) : weaver t:=
 {domain := L, dup := nd, plect:= L.map (fun x => {x}), disj:= (by exact nodup_map_singleton nd ),
  union:= (by ext x; constructor; intro h; apply unionToExists (List.map (fun x => {x}) L) x at h; obtain ⟨a,ah,ah2⟩ := h; simp at ah; obtain ⟨b, bh,bh2⟩ := ah;  rw[← bh2] at ah2; simp at ah2; rw[← ah2] at bh;
              rw[← List.mem_toFinset] at bh;assumption;intro h ;apply unionToExists2 (List.map (fun x => {x}) L) x; have help : x ∈ ({x} : Finset t) := (by simp;);use {x}; simp; rw[← List.mem_toFinset];assumption)}

def IdWeaverS [DecidableEq t] (L : List t) (nd : L.Nodup) : weaverS t :=
 ⟨ IdWeaver L nd, (by intro s h; simp[IdWeaver] at h; obtain ⟨ a, ah,ah1⟩  := h;simp_all; have help: a ∈ {a} := (by rw[Finset.mem_singleton]);rw[ah1] at help;exact ⟨a, help⟩)   ⟩


instance [DecidableEq t] : DecidableEq (weaver t):=
fun w v => if h1 : w.domain = v.domain then
              (if h2 : w.plect = v.plect then
                isTrue (by cases w; cases v; simp_all)
                 else isFalse (by intro h; cases h; exact h2 rfl))
                       else isFalse (by intro h; cases h; exact h1 rfl)


#check List.mem_filter
#check List.filter_sublist


theorem unionS [DecidableEq t]:∀ (L: List (Finset t)), listUnion L = listUnion (L.removeAll [{}]):= by
 intro L
 ext x
 constructor
 intro h
 apply unionToExists L x at h ; obtain ⟨ e,eh,eh2⟩ := h;
 simp[List.removeAll]
 have help : (fun x => !decide (x = ∅)) e = true := (by simp; exact ⟨x, eh2 ⟩)
 let help2:= And.intro eh help
 have help3 : e ∈ List.filter (fun x => (!decide (x = ∅)) ) L := (by simp; simp at help2; assumption )
 have help4 : ∃ e ∈ List.filter (fun x => (!decide (x = ∅))) L,  x ∈ e := (by use e)
 apply unionToExists2 at help4
 assumption
 intro h
 apply unionToExists at h; obtain ⟨ e,eh,eh1⟩ := h; simp[List.removeAll] at eh; obtain ⟨h,h1⟩ := eh
 have help : ∃ e ∈ L, x ∈ e := (by use e)
 apply unionToExists2 at help
 assumption

def restrictWS  [DecidableEq t](w : weaver t)( s : List t)(h : s.Sublist w.domain ): weaverS t:=
  let rw := restrictW w s h
  let wS:= {domain:= rw.domain, dup := rw.dup, plect:= rw.plect.removeAll [{}], disj := (by have help: (rw.plect.removeAll [{}]).Sublist rw.plect:=(by exact List.filter_sublist); let d:= rw.disj; exact List.Pairwise.sublist help d), union:= (by let u:= rw.union; let su := unionS rw.plect; rw[u] at su;symm; assumption)  }
  ⟨wS, (by intro l s; simp[wS] at s; simp[List.removeAll] at s; obtain ⟨s1,s2⟩ := s; simp_all)⟩


def RestrictWIndexS [DecidableEq t](L : List t)(nd : L.Nodup)(w : weaver t)(d : w.domain = L)(s : List ℕ)(h : s.sum = L.length) : List (weaverS t):=
 let P := (divisionS L s h).attach
 P.map (fun u => restrictWS w u.val (by let aux:= divRange2 s L h u.val u.property;rw[d];assumption ))


def SumWIndexS [DecidableEq t](wlist : List (weaverS t))(dis: (wlist.map (fun w => w.val.domain)).Pairwise List.Disjoint): weaverS t:=
 let weavs := (List.map (fun x => x.val) wlist)
 let dis2 : (List.map (fun (w :weaver t) => w.domain) weavs).Pairwise List.Disjoint:= (by let help:= dis; simp[weavs]; have help2: (fun (x :weaver t) => x.domain) ∘ (fun (w : weaverS t) => w.val)= (fun (w : weaverS t) => w.val.domain ):= (by ext i; simp_all);rw[help2]; assumption)
 let aux:= SumWIndex weavs dis2
 ⟨ aux, (by simp_all; let help:= aux.union; intro s; intro h; simp[aux] at h; simp[SumWIndex] at h;obtain ⟨ a, ah,ah2⟩ := h;simp[weavs] at ah; obtain ⟨wS, wSh, wSh2⟩ := ah; let help2:= wS.property; rw[← wSh2] at ah2; specialize help2 s;apply help2 at ah2; simp_all)⟩

def Purge [DecidableEq t](rw : weaver t): weaverS t:=
  let wS:= {domain:= rw.domain, dup := rw.dup, plect:= rw.plect.removeAll [{}], disj := (by have help: (rw.plect.removeAll [{}]).Sublist rw.plect:=(by exact List.filter_sublist); let d:= rw.disj; exact List.Pairwise.sublist help d), union:= (by let u:= rw.union; let su := unionS rw.plect; rw[u] at su;symm; assumption)  }
  ⟨wS, (by intro l s; simp[wS] at s; simp[List.removeAll] at s; obtain ⟨s1,s2⟩ := s; simp_all)⟩


def RestrictWSSum  [DecidableEq t](L : List t)(nd : L.Nodup)(w : weaver t) (d : w.domain = L)(s : List ℕ) (h : s.sum = L.length) : weaverS t:=
 Purge (RestrictWSum L nd w d s h)
-- let WL := RestrictWIndex L nd w d s h
-- let rw:= SumWIndex WL (by let aux:= divRange3 s L h nd;unfold WL;simp[RestrictWIndex];simp[restrictW];assumption)
-- Purge rw

def WithinFactor  [DecidableEq t](L : List t)(nd : L.Nodup)(w : weaver t) (d : w.domain = L)(s : List ℕ) (h : s.sum = L.length) : weaverS t:=
 RestrictWSSum L nd w d s h

theorem th9 [DecidableEq t]: ∀ (L : List t)(nd : L.Nodup)(w : weaver t) (d : w.domain = L)(s : List ℕ) (h : s.sum = L.length),
(((RestrictWSSum L nd w d s h).val).plect).Sublist (RestrictWSum L nd w d s h).plect:= by
 intro L nd w d s h
 simp[RestrictWSSum]
 simp[Purge]
 simp[List.removeAll]



def WithinW  [DecidableEq t](L : List t)(nd : L.Nodup)(w : weaverS t) (d : w.val.domain = L)(s : List ℕ) (h : s.sum = L.length) : Prop :=
 (RestrictWSSum L nd w.val d s h) = w

def Without [DecidableEq t] (L : List t) (nd : L.Nodup)(w : weaver t) (d : w.domain = L)(s : List ℕ) (h : s.sum = L.length) : Prop :=
  (w ≠ (IdWeaver L nd)) ∧ ∀ u ∈ (divisionS L s h).attach, restrictWS w u (by let aux:= divRange2 s L h u u.property; rw[d];assumption) = IdWeaverS u (by let aux:= divRange2 s L h u u.property; apply List.Sublist.nodup aux nd)

def InducedPartition [DecidableEq t] (L : List t) (nd : L.Nodup) (w : weaver t) (d : w.domain = L)
(s : List ℕ) (h : s.sum = L.length) :=
 let aux := RestrictWIndexS L nd w d s h
 aux.map (fun x => x.val.plect.length)



#check List.mem_cons
#check List.pairwise_cons
#check List.map_cons
#check List.flatten_cons
#check List.pairwise_append
#check List.mem_flatten
#check Finset.disjoint_iff_inter_eq_empty
#check Finset.mem_inter



#check List.Pairwise.tail

def th16  [DecidableEq t]: ∀ (W : List (Finset t))(O : List (Finset t))(dsw : W.Pairwise Disjoint)
(ho : ∀ o ∈ O, ¬o = ∅ ),
 (W.map (fun w => (O.filter (fun o => decide (o ⊆ w))).toFinset)).Pairwise Disjoint := by
 intro W O dsw ho
 rw[List.pairwise_map]
 simp
 rw[List.pairwise_iff_forall_sublist]
 intro a b lh
 let help:= List.Pairwise.sublist lh dsw
 simp at help
 unfold Disjoint
 intro z za zb
 simp_all
 by_cases k : z = ∅
 assumption
 simp at k
 obtain ⟨u ⟩ := k
 rename_i hj
 let hg := hj
 apply za at hj
 apply zb at hg
 simp at hj
 simp at hg
 unfold Disjoint at help
 obtain ⟨ j1,j2⟩ := hj
 obtain ⟨ g1, g2 ⟩ := hg
 apply help at j2
 apply j2 at g2
 simp at g2
 specialize ho u
 apply ho at j1
 have help2 : u.Nonempty → ¬ u = ∅ := (by simp_all)
 apply help2 at j1
 tauto

theorem th17 [DecidableEq t] : ∀ (W O : List (Finset t)) (h : ∀ o ∈ O, ∃ w ∈ W, o ⊆ w ),
listUnion (W.map (fun w => (O.filter (fun o => decide (o ⊆ w))).toFinset)) = O.toFinset := by
 intro W O h
 ext x
 constructor
 intro h1
 apply unionToExists at h1
 obtain ⟨e, eh, eh1⟩ := h1
 simp at eh
 obtain ⟨ w, wh, wh2 ⟩ := eh
 rw[← wh2] at eh1
 simp at eh1
 simp_all
 intro h1
 apply unionToExists2
 simp
 specialize h x
 have help: x ∈ O.toFinset → x ∈ O :=(by simp_all)
 apply help at h1
 let h2 := h1
 apply h at h1
 obtain ⟨ a, ah, ah2⟩ := h1
 use a

 theorem th18 [DecidableEq t] : ∀ (s : List ℕ)(L : List t)(nd : L.Nodup)(w : weaver t)(dom : w.domain = L)(h : s.sum = L.length),
 ∀ o ∈ (RestrictWSum L nd w dom s h).plect, ∃ v ∈ w.plect, o ⊆ v := by
  intro s L nd w dom h o ho
  simp[RestrictWSum] at ho
  simp[SumWIndex] at ho
  simp[RestrictWIndex] at ho
  obtain ⟨a, h_1, h1⟩  := ho
  simp[restrictW] at h1
  obtain ⟨ v, vh, vh2 ⟩ := h1
  use v
  constructor
  assumption
  rw[← vh2]
  simp

#check List.pairwise_iff_forall_sublist

def WithoutFactorPre  [DecidableEq t](L : List t)(nd : L.Nodup)(w : weaver t) (d : w.domain = L)(s : List ℕ) (h : s.sum = L.length) : weaver (Finset t):=
 let within := (WithinFactor L nd w d s h)
 let plectum := ((w.plect).map (fun w => (((within.val).plect).filter (fun o => decide (o ⊆ w))).toFinset))
 {domain:= (within.val).plect, dup:= th6 (within.val).plect (And.intro within.property (within.val).disj), plect:= plectum, disj:= th16 w.plect (within.val).plect w.disj within.property,
  union:= (by let help:= th18 s L nd w d h; let help2:= th17 w.plect (within.val).plect (by unfold within; unfold WithinFactor;intro o oh;let aux:= (th9 L nd w d s h); let aux2:= aux.subset oh; specialize help o; apply help at aux2;assumption);unfold plectum; assumption) }




theorem factor_lemma [DecidableEq t] : ∀ (L : List t)(nd : L.Nodup)(w : weaverS t) (d : (w.val).domain = L)(s : List ℕ) (h : s.sum = L.length),
 ∀ a ∈  (w.val).plect, ∃ o ∈  ((WithinFactor L nd (w.val) d s h).val).plect,  o ⊆  a := by
   intro L nd w d s h a ah
   simp[WithinFactor]
   simp[RestrictWSSum]
   simp[Purge]
   let aux:= (w.val).union
   let aux2:= (RestrictWSum L nd w.val d s h).union
   let aux3:= (w.property) a ah
   simp at aux3
   have aux4 : (RestrictWSum L nd w.val d s h).domain = (w.val).domain := (by simp[RestrictWSum];simp[RestrictWIndex];simp[SumWIndex];simp[restrictW]; let help:= divRange4 s L h nd; rw[d]; assumption)
   have aux5: ∃ (x : t), x ∈ a := (by rw[Finset.nonempty_def] at aux3; assumption )
   obtain ⟨ x, xh ⟩ := aux3
   have aux6 : ∃ a ∈ (w.val).plect, x ∈ a := (by use a)
   apply unionToExists2 at aux6
   rw[aux] at aux6
   rw[← aux4] at aux6
   rw[← aux2] at aux6
   apply unionToExists at aux6
   obtain ⟨ p, p1h, p1h1⟩ := aux6
   let pnotempty:= p1h1
   let aux7 := (th18 s L nd w.val d h) p p1h
   obtain ⟨a', a'h, a'h1⟩ := aux7
   apply a'h1 at p1h1
   let aux8:= w.val.disj
   rw[List.pairwise_iff_forall_sublist] at aux8
   by_cases k : a = a'
   use p
   rw[k]
   constructor
   let aux9:= pair_sublist_of_mem (w.val).plect a a' ah a'h
   let aux10: p ∉ [∅] := (by intro l;simp at l;rw[l] at pnotempty;simp at pnotempty)
   simp [List.removeAll_cons]
   constructor
   assumption
   simp at aux10
   assumption
   assumption
   let aux9:= pair_sublist_of_mem (w.val).plect a a' ah a'h
   have aux10 : a ≠ a' := (by simp_all)
   apply aux9 at aux10
   obtain aux10 | aux10 := aux10
   apply aux8 at aux10
   simp[Disjoint] at aux10
   have aux11 : {x} ⊆ a ∧ {x} ⊆ a' := (by simp_all)
   let aux12 : ({x} : Finset t).Nonempty := (by simp)
   obtain ⟨ x1,x2⟩ := aux11
   apply aux10 at x1
   apply x1 at x2
   rw[x2] at aux12
   simp at aux12
   apply aux8 at aux10; simp[Disjoint] at aux10; have aux11 : {x} ⊆ a ∧ {x} ⊆ a' := (by simp_all)
   let aux12 : ({x} : Finset t).Nonempty := (by simp)
   obtain ⟨ x1,x2⟩ := aux11
   apply aux10 at x2
   apply x2 at x1
   rw[x1] at aux12
   simp at aux12


 def WithoutFactor  [DecidableEq t](L : List t)(nd : L.Nodup)(w : weaverS t) (d : w.val.domain = L)(sl : List ℕ) (hl : sl.sum = L.length) : weaverS (Finset t):=
  ⟨ WithoutFactorPre L nd w.val d sl hl, (by intro s; intro h; simp[WithoutFactorPre] at h; obtain ⟨a ,ah,ah1 ⟩:= h; let aux:= (w.property a) ah; let aux2:= factor_lemma L nd w d sl hl a ah;obtain ⟨o, oh, oh1⟩ := aux2; have aux3: o ∈ s := (by rw[← ah1]; simp; constructor; assumption; assumption);simp_all;rw[Finset.nonempty_def];use o) ⟩



theorem th19 [DecidableEq t] : ∀ (W O : List (Finset t)) (h : listUnion W = listUnion O )(dis : W.Pairwise Disjoint)(exi : ∀ o ∈ O, ∃ w ∈ W, o ⊆ w ),
 flat (W.map (fun w => ((O.filter (fun o => decide (o ⊆ w))).toFinset))) = W := by
  intro W O h dis exi
  simp[flat]
  simp[listUnionSet]
  ext i a
  constructor
  intro h1
  simp at h1
  obtain ⟨ a1, a1h,a1h1⟩ := h1
  rw[List.getElem?_eq_some_iff ] at a1h
  have aux : a1 ∈ W := (by let help1:= a1h.snd; let help2:= a1h.fst;rw[← help1]; simp)
  obtain ⟨hq,hq1⟩ := a1h
  simp_all
  symm ; rw[←a1h1]
  ext x
  constructor
  intro hx
  simp at hx
  obtain ⟨ b, bh, bh1⟩ := hx
  obtain ⟨ ch,ch1⟩ := bh
  apply ch1 at bh1
  assumption
  intro xh
  simp
  let aux2 := And.intro xh aux
  have aux3 : ∃ a1 ∈ W, x ∈ a1 := (by use a1)
  apply unionToExists2 at aux3
  rw[h] at aux3
  apply unionToExists at aux3
  obtain ⟨ o, oh, oh1⟩ := aux3
  specialize exi o
  let oh2 := oh
  apply exi at oh
  obtain ⟨ w2,w2h,w2h2⟩ := oh
  let oh3 := oh1
  apply w2h2 at oh1
  rw[List.pairwise_iff_forall_sublist] at dis
  by_cases k : w2 = a1
  rw[k] at w2h2
  use o
  simp_all
  obtain ⟨ j1, j2⟩ := aux2
  have k2 : (a1 ≠ w2) := (by symm; exact k)
  let aux3 := pair_sublist_of_mem W a1 w2 j2 w2h k2
  obtain aux3 | aux3 := aux3
  apply dis at aux3
  simp[Disjoint] at aux3
  have foo1 : {x}⊆ a1 := (by simp_all)
  have foo2 : {x}⊆ w2 := (by simp_all)
  apply aux3 at foo1
  apply foo1 at foo2
  simp at foo2
  apply dis at aux3
  simp[Disjoint] at aux3
  have foo1 : {x}⊆ a1 := (by simp_all)
  have foo2 : {x}⊆ w2 := (by simp_all)
  apply aux3 at foo2
  apply foo2 at foo1
  simp at foo1
  intro h
  simp
  use a
  constructor
  assumption
  rw[List.getElem?_eq_some_iff ] at h
  have aux : a ∈ W := (by let help1:= h.snd; let help2:= h.fst;rw[← help1]; simp)
  obtain ⟨hq,hq1⟩ := h
  ext x
  constructor
  intro h1
  simp at h1
  obtain ⟨ a1,a1h, a1h2⟩ := h1
  obtain ⟨ j1, j2 ⟩ := a1h
  apply j2 at a1h2
  assumption
  intro h1
  simp
  have aux2 : ∃ a ∈ W, x ∈ a := (by use a)
  apply unionToExists2 at aux2
  rw[h] at aux2
  apply unionToExists at aux2
  obtain ⟨ c,ch,ch2⟩ := aux2
  specialize exi c
  let chold := ch
  apply exi at ch
  obtain ⟨w2, w2h,w2h2⟩ := ch
  let dis2:= dis
  rw[List.pairwise_iff_forall_sublist] at dis2
  by_cases k : w2 = a
  rw[k] at w2h2
  use c
  simp_all
  have aux2 : w2 ≠ a := (by simp_all)
  symm at aux2
  let aux3 := pair_sublist_of_mem W a w2 aux w2h aux2
  obtain aux3 | aux3 := aux3
  apply dis2 at aux3
  simp[Disjoint] at aux3
  apply w2h2 at ch2
  have foo1 : {x}⊆ a := (by simp_all)
  have foo2 : {x}⊆ w2 := (by simp_all)
  apply aux3 at foo1
  apply foo1 at foo2
  simp at foo2
  apply dis2 at aux3
  simp[Disjoint] at aux3
  have foo1 : {x}⊆ a := (by simp_all)
  apply w2h2 at ch2
  have foo2 : {x}⊆ w2 := (by simp_all)
  apply aux3 at foo2
  apply foo2 at foo1
  simp at foo1


def factorcomp [DecidableEq t]: ∀ (L : List t)(nd : L.Nodup)(w : weaverS t) (d : w.val.domain = L)(s : List ℕ) (h : s.sum = L.length),
(WithinFactor L nd w.val d s h).val.plect = (WithoutFactor L nd w d s h).val.domain := by
  intro L nd w d s h;
  unfold WithoutFactor; simp_all; unfold WithoutFactorPre;simp_all

def factorcomp2 [DecidableEq t]: ∀ (L : List t)(nd : L.Nodup)(w : weaverS t) (d : w.val.domain = L)(s : List ℕ) (h : s.sum = L.length),
(WithinFactor L nd w.val d s h).val.plect.length = (WithoutFactor L nd w d s h).val.domain.length := by
  intro L nd w d s h;
  unfold WithoutFactor; simp_all; unfold WithoutFactorPre;simp_all



--def factorcomp2 [DecidableEq t]: ∀ (L : List t)(nd : L.Nodup)(w : weaver t) (d : w.domain = L)(s : List ℕ) (h : s.sum = L.length),
--(WithinFactor L nd w d s h).val.plect = (WithoutFactor L nd w d s h).val.domain := by
 -- intro L nd w d s h;
 -- unfold WithoutFactor; unfold Purge; simp_all; unfold WithoutFactorPre;simp_all


#check shiftSame
#check flat
#check WSumDom
#check th19
#check th18

def th20 [DecidableEq t][Inhabited t]: ∀ (L : List t)(nd : L.Nodup)(w : weaverS t) (d : w.val.domain = L)(s : List ℕ) (h : s.sum = L.length),
(compW (WithinFactor L nd w.val d s h) (WithoutFactor L nd w d s h) (factorcomp2 L nd w d s h)) =  w.val   := by
  intro L nd w d s h
  simp[compW]
  let aux:= factorcomp L nd w d s h
  simp[aux]
  let aux2 := shiftSame (WithoutFactor L nd w d s h).val
  simp[aux2]
  have aux3 : listUnion (w.val).plect = listUnion (WithinFactor L nd w.val d s h).val.plect := (by rw[w.val.union]; rw[(WithinFactor L nd w.val d s h).val.union]; simp[WithinFactor];simp[RestrictWSSum]; simp[Purge];  simp[WSumDom L nd w.val d s h] )
  simp[WithoutFactor]
  simp[WithoutFactorPre]
  let help:= WSumDom L nd w.val d s h
  let aux4:= th19 (w.val).plect (WithinFactor L nd w.val d s h).val.plect (by rw[w.val.union]; rw[(WithinFactor L nd w.val d s h).val.union];simp[WithinFactor];simp[RestrictWSSum];simp[Purge]; rw[help]) (w.val).disj (by simp[WithinFactor]; simp[RestrictWSSum]; simp[Purge];intro o oh; have help2 : o ∈ (RestrictWSum L nd w.val d s h).plect := (by simp[List.removeAll] at oh; obtain ⟨ oo, ooh⟩ :=oh; assumption); let help3:= (th18  s L nd w.val d h o);apply help3 at help2; assumption)
  unfold WithoutFactor
  unfold WithoutFactorPre
  -- simp[WithinFactor] at aux4
  -- simp[RestrictWSSum] at aux4
  -- simp[Purge] at aux4

  -- simp[WSumDom L nd w.val d s h]

  let aux5 := (WithinFactor L nd w.val d s h).property
  have aux6 : List.map (fun w_1 ↦ (List.filter (fun o ↦ decide (o ⊆ w_1)) ((WithinFactor L nd (w.val) d s h).val).plect).toFinset) (w.val).plect =  (List.map (fun w_1 ↦ {x ∈ ((WithinFactor L nd (w.val) d s h).val).plect.toFinset | x ⊆ w_1}) (w.val).plect) := (by simp_all)
  rw[aux6] at aux4
  simp[aux4]
  simp[WithinFactor]
  simp[RestrictWSSum]
  simp[Purge]
  simp[WSumDom L nd w.val d s h]

#check th20

def th21 [DecidableEq t][Inhabited t]: ∀ (L : List t)(nd : L.Nodup)(w : weaverS t) (d : w.val.domain = L)(s : List ℕ) (h : s.sum = L.length),
(compWS (WithinFactor L nd w.val d s h) (WithoutFactor L nd w d s h) (factorcomp2 L nd w d s h)) =  w := by
  intro L nd w d s h
  let aux:=  th20 L nd w d s h
  rcases w
  simp_all
  simp[compWS]
  rename_i val pro
  simp_all
  rfl


-- to do (1st of January of 2027)
-- define the generation W of a weaver from a nodup list and sequence whose elements are in the list (needed for Bealer decomposition)
-- define odot product

def odot1 ( A : List (Finset ℕ)) (S : List ℕ)(eq : A.length = S.length) :=
 let c : ℕ → Finset ℕ → Finset (ℕ × ℕ) := fun i => fun a => Finset.image  (fun x => (x,i) ) a
 A.map (fun a => c S[List.idxOf a A]! a)


-- define the operation of selectors
-- prove that within and without properties and uniqueness of decomposition


