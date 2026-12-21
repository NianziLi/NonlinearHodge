import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionCurvature
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionCoordinates
import NonlinearBKNMorphism.Geometry.HarmonicMetric.LocalFiberMetric

/-!
# The fiberwise Kähler metric of the reduced bundle

An isometric compact action descends the model form in the vertical
directions. Local smooth representatives suffice for the coefficient
tests of Definition 4.2. The quotient complex structure on the vertical
directions is the one inherited from the model.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (hd : RealizesDbar F d)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E

open Graphs.Hamiltonian

open private smooth_action from NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionScalar
open private secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

open Subfibrations.RestrictedMetric

local instance realModelBase : IsManifold 𝓘(ℝ,B) ∞ S.carrier := realBaseSmooth B S.carrier
local instance realDimBase : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] (Ω : TwoForm E Y)
  (hinv : ∀ (k : J) y v w, val Ω (i.hom k • y)
      ![D E E (fun t => i.hom k • t) y v,D E E (fun t => i.hom k • t) y w] = val Ω y ![v,w])

omit [T2Space Y] [SecondCountableTopology Y] [T2Space X] [SecondCountableTopology X]
    [IsManifold 𝓘(ℝ,S.model × E) ∞ X] [IsManifold 𝓘(ℂ,S.model × E) 1 X]
    [IsManifold 𝓘(ℝ,E) ∞ Y] [FiniteDimensional ℝ E] in
include hinv in
theorem descended_exists : ∃ Z, Restricts Q i Ω Z := by
  choose c hc using fiberChart_exists Q i
  let Z : TwoForm A X := fun x =>
    (val Ω ((c x).coord x)).compContinuousLinearMap (D A E (c x).coord x)
  refine ⟨Z,?_⟩
  intro r y v w
  let q := fun z => Q.q (i.inc r,z)
  let x := q y
  have hr : i.bundle.proj r ∈ (c x).U := by
    rw [← i.over,← Q.over _ y]
    exact hc x
  obtain ⟨k,hk⟩ := (c x).frame r hr
  have eq : (c x).coord ∘ q = fun z => i.hom k • z := funext hk
  have hq := (secondAxis ((Q.smoothQ (i.inc r,y)).mdifferentiableAt (by simp))).1
  have hm := mfderiv_comp y (((c x).smooth x (hc x)).mdifferentiableAt (by simp)) hq
  rw [eq] at hm
  have hd (a : E) : D A E (c x).coord x (D E A q y a) = D E E (fun z => i.hom k • z) y a :=
    (DFunLike.congr_fun hm a).symm
  change val Ω ((c x).coord (Q.q (i.inc r,y)))
    (D A E (c x).coord x ∘ ![D E A q y v,D E A q y w]) = _
  have ha : D A E (c x).coord x ∘ ![D E A q y v,D E A q y w] =
      ![D E E (fun z => i.hom k • z) y v,D E E (fun z => i.hom k • z) y w] := by
    funext d
    fin_cases d
    · exact hd v
    · exact hd w
  rw [ha,hk,hinv]

variable {Z : TwoForm (S.model × E) X} (hz : Restricts Q i Ω Z)
  (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

include base hz in
theorem local_pull : LocalPull F Z Ω := by
  intro x
  obtain ⟨c,hc⟩ := fiberChart_exists Q i x
  refine ⟨Q.f ⁻¹' c.U,c.coord,c.op.preimage Q.holF.continuous,hc,
    fun z h => (c.smooth z h).contMDiffWithinAt,?_⟩
  intro z h v w
  have hv (a : verticalSpace B E F.f z) : D A B Q.f z a.val = 0 := by
    rw [base]
    exact a.property
  have he := hz (c.sectionMap (Q.f z)) (c.coord z)
    (D A E c.coord z v.val) (D A E c.coord z w.val)
  rwa [c.inverse z h,c.inverse_D z h _ (hv v),c.inverse_D z h _ (hv w)] at he

include base hd hz hΩ in
private theorem type_pos (x : X) (v w : verticalSpace B E F.f x) :
    val Z x ![(F.J x v).val,(F.J x w).val] = val Z x ![v.val,w.val] ∧
    (v ≠ 0 → 0 < val Z x ![v.val,(F.J x v).val]) := by
  obtain ⟨c,hc⟩ := fiberChart_exists Q i x
  let r := c.sectionMap (Q.f x)
  let y := c.coord x
  let q := fun z => Q.q (i.inc r,z)
  let m := D A E c.coord x
  have hv (a : verticalSpace B E F.f x) : D E A q y (m a.val) = a.val :=
    c.inverse_D x hc _ (by rw [base]; exact a.property)
  have hj (a : verticalSpace B E F.f x) : D E A q y (Complex.I • m a.val) = (F.J x a).val := by
    rw [show D E A q y (Complex.I • m a.val) = _ from fiber_linear Q i r y _,
      hv,← inducedJ_vertical F d]
    exact (hd x a.val).symm
  have he (u t : E) : val Z x ![D E A q y u,D E A q y t] = val Ω y ![u,t] := by
    have he' := hz r y u t
    rw [show Q.q (i.inc r,y) = x from c.inverse x hc] at he'
    exact he'
  constructor
  · have h₁ := he (Complex.I • m v.val) (Complex.I • m w.val)
    have h₂ := he (m v.val) (m w.val)
    rw [hj,hj] at h₁
    rw [hv,hv] at h₂
    exact h₁.trans ((hΩ.2.1 y _ _).trans h₂.symm)
  · intro hv'
    have hmv : m v.val ≠ 0 := by
      intro h
      apply hv'
      apply Subtype.ext
      exact (hv v).symm.trans (by rw [h,map_zero]; rfl)
    have h₁ := he (m v.val) (Complex.I • m v.val)
    rw [hv,hj] at h₁
    rw [h₁]
    exact hΩ.2.2 ⟨y,m v.val⟩ hmv

include base hd hinv hΩ in
theorem fiber_metric (hc : ClosedTwo Ω) : ∃ g : FiberwiseKahlerMetric F, Isometric Q i base g Ω := by
  obtain ⟨Z,hz⟩ := descended_exists Q i Ω hinv
  have h := type_pos Q i base hd Ω hz hΩ
  let g := localFiberMetric F Z Ω hΩ.1 hc (local_pull Q i base Ω hz)
    (fun x v w => (h x v w).1) (fun x v => (h x v v).2)
  exact ⟨g,fun r y v w => hz r y v w⟩

end NonlinearBKNMorphism.Polarized.Principal
