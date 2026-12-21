import NonlinearBKNMorphism.Geometry.Energy.PrincipalHiggsDeformations
import NonlinearBKNMorphism.Geometry.Energy.CurvePartition

/-!
Descent for the fixed-curve calculation in Li–Sheng near line 2749.
A deformation of J is an integrable relative principal Dolbeault
structure. We allow arbitrary smooth local splittings of the marked
principal lift. Their transitions are equivariant dual fiber maps.
The smooth splitting used in the coefficient calculation is constructed
by a partition of unity, and its choice disappears on the quotient.
-/

noncomputable section

open Complex LieAlgebra Filter Set
open scoped Topology ContDiff Classical

namespace ComplexFiberBundle.Geometry.Energy.HiggsJets

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  {H : FixedPair P}

/-- Smooth descent data for a principal lift with fixed special fiber,
a relative principal structure and a Higgs field. One neighborhood
can be selected at each point of an arbitrary trivializing cover.
The additive cocycle is the composition law of the dual fiber maps,
proved in FiberMap.exp_comp and FiberMap.exp_velocity. -/
structure Marked (H : FixedPair P) where
  U : X → Set X
  opened : ∀ a, IsOpen (U a)
  contains : ∀ a, a ∈ U a
  localJet : X → LocalJet H
  transition : X → X → GaugeTable C ι
  regular : ∀ a b x, x ∈ U a → x ∈ U b →
    FormAt P weightZero (speed (transition a b)) x
  cocycle : ∀ a b k x, x ∈ U a → x ∈ U b → x ∈ U k →
    ∀ i, x ∈ (j.e i).source →
      speed (transition a k) i (j.e i x) =
        speed (transition a b) i (j.e i x) + speed (transition b k) i (j.e i x)
  integrable : ∀ a x, x ∈ U a → SolvesAt (localJet a) x
  glue : ∀ a b x, x ∈ U a → x ∈ U b → Acts (transition a b) (localJet a) (localJet b) x

def Marked.c (Q : Marked H) (a b : X) := speed (Q.transition a b)

/-- In local holomorphic splittings the transition velocity is
holomorphic. The formulation by integrable structures also permits
using smooth splittings before any local holomorphic gauge is chosen. -/
theorem transition_holomorphic (Q : Marked H) (a b x : X)
    (ha : x ∈ Q.U a) (hb : x ∈ Q.U b) (i : ι) (hi : x ∈ (j.e i).source)
    (h : (Q.localJet b).coeff.1 i (j.e i x) = (Q.localJet a).coeff.1 i (j.e i x))
    (l : L →ₗ[ℂ] ℂ) :
    DifferentiableAt ℂ (fun w => l (Q.c a b i w)) (j.e i x) := by
  have e := (acts_iff _ _ _ _).mp (Q.glue a b x ha hb)
  have k := (e i hi).1
  rw [h, sub_self] at k
  apply ScalarBar.hol
  simpa only [Marked.c, map_zero] using k l

/-- A global smooth splitting, expressed in the original local frames. -/
structure Splitting (Q : Marked H) where
  a : X → Table ι L
  regular : ∀ k x, x ∈ Q.U k → FormAt P weightZero (a k) x
  difference : ∀ k m x, x ∈ Q.U k → x ∈ Q.U m →
    ∀ i, x ∈ (j.e i).source →
      a k i (j.e i x) = Q.c k m i (j.e i x) + a m i (j.e i x)

/-- The smooth splitting formula aᵢ = ∑ₖ ρₖ cᵢₖ. Terms outside the
corresponding intersection vanish on a neighborhood. -/
def weightedSplitting (Q : Marked H) (W : Weights j Q.U) : Splitting Q where
  a := fun a => ∑ k ∈ W.indices, W.term k (Q.c a k)
  regular := by
    intro a x ha
    refine FormAt.sum (fun k => W.term k (Q.c a k)) ?_ W.indices
    intro k
    exact W.regular_term k (Q.c a k) x (fun hk => Q.regular a k x ha hk)
  difference := by
    intro a b x ha hb i hi
    simp only [Finset.sum_apply, Weights.term, (j.e i).left_inv hi]
    calc
      (∑ k ∈ W.indices, W.val k x • Q.c a k i (j.e i x)) =
          ∑ k ∈ W.indices, W.val k x •
            (Q.c a b i (j.e i x) + Q.c b k i (j.e i x)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : x ∈ Q.U k
        · exact congrArg (fun v : L => W.val k x • v) (Q.cocycle a b k x ha hb hk i hi)
        · have hz : W.val k x = 0 :=
            (show W.val k =ᶠ[𝓝 x] (fun _ => 0) from W.small k x hk).eq_of_nhds
          rw [hz, zero_smul, zero_smul]
      _ = _ := by
        simp only [smul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_smul, W.total x, one_smul]

theorem splitting_exists [T2Space X] [CompactSpace X] (Q : Marked H) :
    Nonempty (Splitting Q) := by
  obtain ⟨W⟩ := weights_exist j Q.U (fun x => (Q.opened x).mem_nhds (Q.contains x))
  exact ⟨weightedSplitting Q W⟩

namespace Splitting

variable {Q : Marked H} (A : Splitting Q)

def adjusted (a : X) : Coeff ι L := (Q.localJet a).coeff + boundary H (A.a a)

theorem adjusted_closed (a x : X) (hx : x ∈ Q.U a) : ClosedAt H (A.adjusted a) x :=
  ((solves_iff _ _).mp (Q.integrable a x hx)).add
    (boundary_closed H (Q.opened a) (A.regular a) x hx)

theorem adjusted_move (a x : X) (hx : x ∈ Q.U a) :
    Move H (Q.localJet a).coeff (A.adjusted a) (A.a a) x :=
  Move.boundary_move H _ (A.regular a x hx)

theorem agree (a b x : X) (ha : x ∈ Q.U a) (hb : x ∈ Q.U b) :
    SameAt j x (A.adjusted a).1 (A.adjusted b).1 ∧
      SameAt j x (A.adjusted a).2 (A.adjusted b).2 := by
  have e : SameNear j x (A.a a) (Q.c a b + A.a b) := by
    refine sameNear_of_local (inter_mem ((Q.opened a).mem_nhds ha)
      ((Q.opened b).mem_nhds hb)) ?_
    intro y hy i hi
    exact A.difference a b y hy.1 hy.2 i hi
  have m : Move H (Q.localJet a).coeff (Q.localJet b).coeff (Q.c a b) x :=
    (acts_iff _ _ _ _).mp (Q.glue a b x ha hb)
  exact (A.adjusted_move a x ha).unique ((m.add (A.adjusted_move b x hb)).parameter e)

def joined : Coeff ι L :=
  (patch j (fun a => (A.adjusted a).1), patch j (fun a => (A.adjusted a).2))

theorem near_adjusted (a x : X) (hx : x ∈ Q.U a) :
    SameNear j x A.joined.1 (A.adjusted a).1 ∧
      SameNear j x A.joined.2 (A.adjusted a).2 := by
  constructor
  · exact patch_near ((Q.opened a).mem_nhds hx)
      (fun y hy => (A.agree y a y (Q.contains y) hy).1)
  · exact patch_near ((Q.opened a).mem_nhds hx)
      (fun y hy => (A.agree y a y (Q.contains y) hy).2)

def cycle (A : Splitting Q) : Cycle H where
  val := A.joined
  offB := patch_off j (fun a => (A.adjusted a).1)
  offF := patch_off j (fun a => (A.adjusted a).2)
  good := by
    intro x
    obtain ⟨hb, hf⟩ := A.near_adjusted x x (Q.contains x)
    exact (A.adjusted_closed x x (Q.contains x)).congr hb hf

end Splitting

def Represents (Q : Marked H) (v : Cycle H) : Prop :=
  ∃ A : Splitting Q, ∀ a x, x ∈ Q.U a →
    Move H (Q.localJet a).coeff v.val (A.a a) x

theorem represents_cycle {Q : Marked H} (A : Splitting Q) : Represents Q A.cycle := by
  refine ⟨A, ?_⟩
  intro a x hx
  obtain ⟨hb, hf⟩ := A.near_adjusted a x hx
  exact (A.adjusted_move a x hx).target hb.values hf.values

/-- An isomorphism of marked principal lifts is a family of actual
identity-reducing equivariant fiber maps on the common refinement.
The last equation is compatibility with both transition cocycles. -/
def Isomorphic (Q R : Marked H) : Prop :=
  ∃ g : X → X → GaugeTable C ι,
    (∀ a b x, x ∈ Q.U a → x ∈ R.U b → FormAt P weightZero (speed (g a b)) x) ∧
    (∀ a b x, x ∈ Q.U a → x ∈ R.U b → Acts (g a b) (Q.localJet a) (R.localJet b) x) ∧
    ∀ a a' b b' x, x ∈ Q.U a → x ∈ Q.U a' → x ∈ R.U b → x ∈ R.U b' →
      ∀ i, x ∈ (j.e i).source →
        speed (g a b) i (j.e i x) + R.c b b' i (j.e i x) =
          Q.c a a' i (j.e i x) + speed (g a' b') i (j.e i x)

/-- Changes of smooth splitting are exactly global gauge variations.
In the forward direction the local velocities −aᵢ + gᵢⱼ + bⱼ glue.
In the reverse direction the corresponding expression is aᵢ + u − bⱼ. -/
theorem isomorphic_iff {Q R : Marked H} {v w : Cycle H}
    (hv : Represents Q v) (hw : Represents R w) :
    Isomorphic Q R ↔ Homologous v w := by
  obtain ⟨A, va⟩ := hv
  obtain ⟨B, wb⟩ := hw
  constructor
  · rintro ⟨g, regular, acts, compat⟩
    let t := fun a b => -A.a a + speed (g a b) + B.a b
    have agree (a a' b b' x : X) (ha : x ∈ Q.U a) (ha' : x ∈ Q.U a')
        (hb : x ∈ R.U b) (hb' : x ∈ R.U b') : SameAt j x (t a b) (t a' b') := by
      intro i hi
      have e := compat a a' b b' x ha ha' hb hb' i hi
      have eg : speed (g a b) i (j.e i x) =
          Q.c a a' i (j.e i x) + speed (g a' b') i (j.e i x) - R.c b b' i (j.e i x) :=
        eq_sub_iff_add_eq.mpr e
      simp only [t, Pi.add_apply, Pi.neg_apply]
      rw [A.difference a a' x ha ha' i hi, B.difference b b' x hb hb' i hi, eg]
      abel
    let u := patch j (fun y => t y y)
    have near (a b x : X) (ha : x ∈ Q.U a) (hb : x ∈ R.U b) :
        SameNear j x u (t a b) := by
      refine patch_near (inter_mem ((Q.opened a).mem_nhds ha)
        ((R.opened b).mem_nhds hb)) ?_
      intro y hy
      exact agree y a y b y (Q.contains y) hy.1 (R.contains y) hy.2
    have hu : GlobalForm P weightZero u := by
      refine ⟨patch_off _ _, ?_⟩
      intro x
      have ha := Q.contains x
      have hb := R.contains x
      have ht : FormAt P weightZero (t x x) x :=
        ((A.regular x x ha).neg.add (regular x x x ha hb)).add (B.regular x x hb)
      exact ht.congr (near x x x ha hb)
    refine ⟨⟨u, hu⟩, ?_⟩
    intro x
    have ha := Q.contains x
    have hb := R.contains x
    have m := (acts_iff _ _ _ _).mp (acts x x x ha hb)
    have h : Move H v.val w.val (t x x) x :=
      (((va x x ha).neg.add m).add (wb x x hb))
    exact h.parameter (near x x x ha hb)
  · rintro ⟨u, hu⟩
    let t := fun a b => A.a a + u.val + -B.a b
    let g := fun a b => expTable C (t a b)
    have hg (a b : X) : speed (g a b) = t a b := speed_exp C _
    refine ⟨g, ?_, ?_, ?_⟩
    · intro a b x ha hb
      rw [hg]
      exact ((A.regular a x ha).add (u.property.regular x)).add (B.regular b x hb).neg
    · intro a b x ha hb
      rw [acts_iff, hg]
      exact ((va a x ha).add (hu x)).add (wb b x hb).neg
    · intro a a' b b' x ha ha' hb hb' i hi
      rw [hg, hg]
      simp only [t, Pi.add_apply, Pi.neg_apply]
      rw [A.difference a a' x ha ha' i hi, B.difference b b' x hb hb' i hi]
      abel

/-- A globally defined relative structure is a marked lift with the
identity transition maps in every splitting. -/
def constantLift (D : Deformation H) : Marked H where
  U := fun _ => univ
  opened := fun _ => isOpen_univ
  contains := fun _ => mem_univ _
  localJet := fun _ => D.jet
  transition := fun _ _ => expTable C 0
  regular := by
    intro a b x ha hb
    rw [speed_exp]
    exact FormAt.zero P weightZero x
  cocycle := by
    intro a b k x ha hb hk i hi
    simp only [speed_exp, Pi.zero_apply, zero_add]
  integrable := fun _ x _ => D.integrable x
  glue := by
    intro a b x ha hb
    rw [acts_iff, speed_exp]
    exact Move.zero _ _ _

def constantSplitting (D : Deformation H) : Splitting (constantLift D) where
  a := fun _ => 0
  regular := fun _ x _ => FormAt.zero P weightZero x
  difference := by
    intro a b x ha hb i hi
    change (0 : L) = speed (expTable C (0 : Table ι L)) i (j.e i x) + 0
    rw [speed_exp]
    exact (zero_add _).symm

theorem represents_constant (D : Deformation H) : Represents (constantLift D) (coefficients D) :=
  ⟨constantSplitting D, fun _ x _ => Move.zero H D.jet.coeff x⟩

theorem represents_assembled (v : Cycle H) : Represents (constantLift (assemble v)) v := by
  have h := represents_constant (assemble v)
  rw [coefficients_assemble] at h
  exact h

section Compact

variable [T2Space X] [CompactSpace X]

def representative (Q : Marked H) : Cycle H :=
  (Classical.choice (splitting_exists Q)).cycle

theorem represents_representative (Q : Marked H) : Represents Q (representative Q) :=
  represents_cycle (Classical.choice (splitting_exists Q))

theorem marked_iff (Q R : Marked H) :
    Isomorphic Q R ↔ Homologous (representative Q) (representative R) :=
  isomorphic_iff (represents_representative Q) (represents_representative R)

def markedSetoid (H : FixedPair P) : Setoid (Marked H) :=
  comparisonSetoid Isomorphic representative marked_iff

theorem marked_retraction (v : Cycle H) :
    Homologous (representative (constantLift (assemble v))) v := by
  let Q := constantLift (assemble v)
  exact (isomorphic_iff (represents_representative Q) (represents_assembled v)).mp
    ((markedSetoid H).iseqv.refl Q)

def markedClassification (H : FixedPair P) :
    Quotient (markedSetoid H) ≃ Quotient (dolbeaultSetoid H) :=
  compareQuotients (markedSetoid H) representative (fun v => constantLift (assemble v))
    marked_iff marked_retraction

/-- The induced identification is independent of the partition and of
the splitting. This characterizes it on every Dolbeault representative. -/
theorem marked_on_representatives (Q : Marked H) (v : Cycle H) (h : Represents Q v) :
    markedClassification H (Quotient.mk (markedSetoid H) Q) =
      Quotient.mk (dolbeaultSetoid H) v := by
  change Quotient.mk (dolbeaultSetoid H) (representative Q) =
    Quotient.mk (dolbeaultSetoid H) v
  exact Quotient.sound ((isomorphic_iff (represents_representative Q) h).mp
    ((markedSetoid H).iseqv.refl Q))

end Compact

end ComplexFiberBundle.Geometry.Energy.HiggsJets

end
