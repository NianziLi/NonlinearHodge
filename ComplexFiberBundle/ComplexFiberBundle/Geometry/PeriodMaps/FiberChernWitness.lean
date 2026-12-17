import ComplexFiberBundle.Geometry.PeriodMaps.HolomorphicUnitExponential
import Mathlib.Tactic.LinearCombination

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
  {X : Type} [TopologicalSpace X] [ChartedSpace D X]
  {S : Type} [TopologicalSpace S] {f : X → S} {U : Opens X}

/-- A local choice of frames for a bundle represented by an unrestricted
degree-one code. The transitions on overlaps are b i − b j. -/
structure LocalFrames (p : Code (unitCoeff D X) U) (K : Set X) where
  I : Type
  W : I → Opens X
  cover : ∀ x ∈ K, ∃ i : I, x ∈ W i
  b : I → X → UnitValue
  compat : ∀ i (x : X), x ∈ W i → p.rep x - b i ∈ unitCoeff D X x

namespace LocalFrames
variable {D} {K : Set X} {p : Code (unitCoeff D X) U}

theorem transition (F : LocalFrames D p K) {i j : F.I} {x : X}
    (hi : x ∈ F.W i) (hj : x ∈ F.W j) : F.b i - F.b j ∈ unitCoeff D X x := by
  rw [show F.b i - F.b j = (p.rep x - F.b j) - (p.rep x - F.b i) by abel]
  exact (unitCoeff D X x).sub_mem (F.compat j x hj) (F.compat i x hi)

/-- The normalized transition logarithms are continuous on the overlaps
in K. Their integral coboundary is required to be the coboundary of a
locally constant integer cochain on that same cover. Allowing arbitrary
frames includes passage to refinements. -/
def ChernZero (F : LocalFrames D p K) : Prop :=
  ∃ (l : F.I → F.I → X → ℂ) (n : F.I → F.I → X → ℤ),
    (∀ i j x, x ∈ K → x ∈ F.W i → x ∈ F.W j →
      ContinuousWithinAt (l i j) K x ∧ ContinuousWithinAt (n i j) K x ∧
      expUnit (l i j x) = F.b i x - F.b j x) ∧
    ∀ i j k x, x ∈ K → x ∈ F.W i → x ∈ F.W j → x ∈ F.W k →
      l i j x + l j k x - l i k x =
        (↑(n i j x + n j k x - n i k x : ℤ) : ℂ)

/-- An auxiliary additive *continuous* cocycle on the closed fiber. -/
def Lifts (F : LocalFrames D p K) (l : F.I → F.I → X → ℂ) : Prop :=
  (∀ i j x, x ∈ K → x ∈ F.W i → x ∈ F.W j →
    ContinuousWithinAt (l i j) K x ∧ expUnit (l i j x) = F.b i x - F.b j x) ∧
  ∀ i j k x, x ∈ K → x ∈ F.W i → x ∈ F.W j → x ∈ F.W k →
    l i j x + l j k x = l i k x

theorem chernZero_iff (F : LocalFrames D p K) : F.ChernZero ↔ ∃ l, F.Lifts l := by
  constructor
  · rintro ⟨l,n,hn,hc⟩
    refine ⟨fun i j x => l i j x - n i j x, ?_, ?_⟩
    · intro i j x hx hi hj
      obtain ⟨hl,ha,he⟩ := hn i j x hx hi hj
      refine ⟨hl.sub ((Complex.isClosedEmbedding_intCast.continuous.tendsto _).comp ha), ?_⟩
      rw [map_sub, expUnit_int, sub_zero, he]
    · intro i j k x hx hi hj hk
      have h := hc i j k x hx hi hj hk
      push_cast at h
      linear_combination h
  · rintro ⟨l,hl,hc⟩
    refine ⟨l,0,?_,?_⟩
    · intro i j x hx hi hj
      exact ⟨(hl i j x hx hi hj).1,continuousWithinAt_const,(hl i j x hx hi hj).2⟩
    · intro i j k x hx hi hj hk
      simp [hc i j k x hx hi hj hk]

end LocalFrames

def FiberChernZero (p : Code (unitCoeff D X) U) (K : Set X) : Prop :=
  ∃ F : LocalFrames D p K, F.ChernZero

/-- The exponentiated class has zero Chern cocycle. -/
theorem expCode_chernZero (a : Code (oxCoeff D X) U) {K : Set X} (hK : K ⊆ U) :
    FiberChernZero D ((expCoeff D X).mapCode a) K := by
  have h (x : ↥U) : ∃ b : X → ℂ, ∃ W : Opens X, x.val ∈ W ∧
      ∀ y ∈ W, a.rep y - b ∈ oxCoeff D X y := by
    obtain ⟨b,hb⟩ := a.lift x x.property
    obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp hb
    exact ⟨b,⟨W,ho⟩,hx,fun _ hy => hW hy⟩
  choose b W hc hb using h
  let F : LocalFrames D ((expCoeff D X).mapCode a) K :=
    { I := ↥U
      W := W
      cover := fun x hx => ⟨⟨x,hK hx⟩,hc _⟩
      b := fun i => expFun (b i)
      compat := by
        intro i x hx
        change expFun (a.rep x) - expFun (b i) ∈ unitCoeff D X x
        rw [← map_sub]
        exact expCoeff D X x _ (hb i x hx) }
  refine ⟨F,F.chernZero_iff.mpr ⟨fun i j => b i - b j,?_,?_⟩⟩
  · intro i j x _ hi hj
    have ht : b i - b j ∈ oxCoeff D X x := by
      rw [show b i - b j = (a.rep x - b j) - (a.rep x - b i) by abel]
      exact (oxCoeff D X x).sub_mem (hb j x hj) (hb i x hi)
    change ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (b i - b j) z at ht
    exact ⟨ht.self_of_nhds.continuousAt.continuousWithinAt,map_sub expUnit _ _⟩
  · intro i j k x _ _ _ _
    simp only [Pi.sub_apply,sub_add_sub_cancel]

theorem fiberChern_transfer {V : Opens X} {p : Code (unitCoeff D X) U}
    {q : Code (unitCoeff D X) V} {K : Set X}
    (h : ∃ v : X → UnitValue, ∀ x ∈ K, ∀ᶠ y in 𝓝 x,
      q.rep y - p.rep y - v ∈ unitCoeff D X y)
    (hp : FiberChernZero D p K) : FiberChernZero D q K := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨F,hF⟩ := hp
  let W : F.I → Opens X := fun i =>
    ⟨(F.W i : Set X) ∩ interior {y | q.rep y - p.rep y - v ∈ unitCoeff D X y},
      (F.W i).isOpen.inter isOpen_interior⟩
  let G : LocalFrames D q K :=
    { I := F.I
      W := W
      cover := by
        intro x hx
        obtain ⟨i,hi⟩ := F.cover x hx
        exact ⟨i,hi,mem_interior_iff_mem_nhds.mpr (hv x hx)⟩
      b := fun i => F.b i + v
      compat := by
        intro i x hx
        rw [show q.rep x - (F.b i + v) =
          (q.rep x - p.rep x - v) + (p.rep x - F.b i) by abel]
        exact (unitCoeff D X x).add_mem (interior_subset (s := {y | q.rep y - p.rep y - v ∈ unitCoeff D X y}) hx.2) (F.compat i x hx.1) }
  obtain ⟨l,hl,hc⟩ := F.chernZero_iff.mp hF
  refine ⟨G,G.chernZero_iff.mpr ⟨l,?_,?_⟩⟩
  · intro i j x hx hi hj
    obtain ⟨h₁,h₂⟩ := hl i j x hx hi.1 hj.1
    refine ⟨h₁,?_⟩
    change expUnit (l i j x) = (F.b i x + v x) - (F.b j x + v x)
    rw [add_sub_add_right_eq_sub,h₂]
  · intro i j k x hx hi hj hk
    exact hc i j k x hx hi.1 hj.1 hk.1

theorem fiberChern_congr {K : Set X} (hK : K ⊆ U) {p q : Code (unitCoeff D X) U}
    (e : clQ p = clQ q) (hp : FiberChernZero D p K) : FiberChernZero D q K := by
  obtain ⟨v,hv⟩ := (eq_classes p q).mp e
  exact fiberChern_transfer D ⟨v,fun x hx =>
    (U.isOpen.eventually_mem (hK hx)).mono (fun y hy => hv y hy)⟩ hp

theorem fiberChern_trim {V : Opens X} (i : U ≤ V) {p : Code (unitCoeff D X) V}
    {K : Set X} : FiberChernZero D (trim i p) K ↔ FiberChernZero D p K := by
  constructor <;> intro h <;> refine fiberChern_transfer D ?_ h <;>
    refine ⟨0,fun _ _ => Eventually.of_forall fun y => ?_⟩ <;>
    change p.rep y - p.rep y - 0 ∈ unitCoeff D X y <;>
    rw [sub_self, sub_zero] <;> exact (unitCoeff D X y).zero_mem

/-- Degree zero on the individual fiber measured by the integral Čech
first Chern class, with no choice of a section over the base. -/
def degreeZeroAt (hf : Continuous f) (s : S) (a : ContinuousGerm hf (unitCoeff D X) s) : Prop :=
  ∃ (U : Opens S) (hs : s ∈ U) (p : Code (unitCoeff D X) (preOpen hf U)),
    a = openGerm hf (unitCoeff D X) U (clQ p) hs ∧ FiberChernZero D p {x | f x = s}

theorem degreeZero_open (hf : Continuous f) {V : Opens S} {s : S} (hs : s ∈ V)
    (p : Code (unitCoeff D X) (preOpen hf V)) :
    degreeZeroAt D hf s (openGerm hf (unitCoeff D X) V (clQ p) hs) ↔
      FiberChernZero D p {x | f x = s} := by
  constructor
  · rintro ⟨W,hw,q,he,hq⟩
    obtain ⟨T,ht,i,j,hij⟩ := (openGerms_equal hf _ _ _ _).mp he
    have hk : {x | f x = s} ⊆ preOpen hf T := by
      intro x hx
      change f x ∈ T
      rw [show f x = s from hx]
      exact ht
    apply (fiberChern_trim D (pre_le hf i)).mp
    exact fiberChern_congr D hk (p := trim (pre_le hf j) q) hij.symm
      ((fiberChern_trim D _).mpr hq)
  · exact fun h => ⟨V,hs,p,rfl,h⟩

theorem expGerm_degreeZero (hf : Continuous f) (s : S)
    (a : ContinuousGerm hf (oxCoeff D X) s) :
    degreeZeroAt D hf s ((expCoeff D X).mapGerm hf s a) := by
  refine Quot.inductionOn a ?_
  rintro ⟨V,hv,b⟩
  refine Quot.inductionOn b ?_
  intro p
  refine ⟨V,hv,(expCoeff D X).mapCode p,rfl,expCode_chernZero D p ?_⟩
  intro x hx
  change f x ∈ V
  rw [show f x = s from hx]
  exact hv

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
