import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyByDimension
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveFamilyClassification

noncomputable section
open Filter Topology Set
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open SurfaceMarking SurfaceMarking.MarkedClassification SurfaceMarking.MarkedAtlas
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedPoints SurfaceMarking.MarkedSeparation
open ProductComparison
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

universe u v w

variable {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S]
  {B : Type w} [TopologicalSpace B] {Y : Type u} [TopologicalSpace Y]
  {p : Y → B} (A : SmoothProjectiveCurves p) (hn : ∀ t, Nonempty (CurveFiber p t))
  (o : SurfaceOrientation S) (m : ∀ b, S ≃ₜ CurveFiber p b)

/-- The given marking on the original fibers, read on a clopen stratum. -/
def stratumMark (d : ℕ) (b : ↥(stratum A d)) :
    S ≃ₜ CurveFiber (stratumProjection A d) b :=
  (m b.val).trans (stratumFiber A b).symm

/-- Smoothness and orientation of a global product can be checked in the
atlases of the dimension strata, which form a disjoint open cover. -/
def SmoothOrientedOn (ρ : Y → S) (d : ℕ) : Prop :=
  let F := stratumFamily A hn d
  let hd := stratum_dimension A hn d
  let _ := baseCharts F hd
  let _ := totalCharts F hd
  let _ := charts F (stratum_nonempty A hn d)
  (∀ b, DirectMark o (stratumMark A m d b)) ∧
  ContMDiff ((𝓘(ℝ,Base d)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,Base d × ℂ) ∞
    (fun z : ↥(stratum A d) × S => (stratumMark A m d z.1 z.2).val) ∧
  ContMDiff 𝓘(ℝ,Base d × ℂ) 𝓘(ℝ,SurfaceMarking.Plane) ∞
    (fun y : ↥(p ⁻¹' stratum A d) => ρ y.val)

section Target

variable (V L : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    [TopologicalSpace ↥(smoothClasses.{u,v} o)] [ChartedSpace V ↥(smoothClasses.{u,v} o)]
    [TopologicalSpace (TotalSpace.{u,v} o)] [ChartedSpace L (TotalSpace.{u,v} o)]

def HolomorphicOnStratum (d : ℕ) (ψ : ↥(stratum A d) → ↥(smoothClasses.{u,v} o)) : Prop :=
  let _ := baseCharts (stratumFamily A hn d) (stratum_dimension A hn d)
  ContMDiff 𝓘(ℂ,Base d) 𝓘(ℂ,V) 1 ψ

def MarkedIsoOnStratum (d : ℕ) (ψ : ↥(stratum A d) → ↥(smoothClasses.{u,v} o))
    (e : ↥(p ⁻¹' stratum A d) ≃ₜ Pullback (base o) ψ) : Prop :=
  let F := stratumFamily A hn d
  let hd := stratum_dimension A hn d
  let _ := baseCharts F hd
  let _ := totalCharts F hd
  let _ := charts F (stratum_nonempty A hn d)
  MarkedIso (Base d) (Base d × ℂ) L (atlas F (stratum_nonempty A hn d))
    (stratumMark A m d) ψ e

omit [TopologicalSpace ↥(smoothClasses.{u,v} o)] in
theorem markedIsoOnStratum_unique (d : ℕ) (ψ : ↥(stratum A d) → ↥(smoothClasses.{u,v} o))
    (e g : ↥(p ⁻¹' stratum A d) ≃ₜ Pullback (base o) ψ)
    (he : MarkedIsoOnStratum A hn o m L d ψ e) (hg : MarkedIsoOnStratum A hn o m L d ψ g) :
    e = g := by
  let F := stratumFamily A hn d
  let _ := charts F (stratum_nonempty A hn d)
  let hx := atlas F (stratum_nonempty A hn d)
  apply Homeomorph.ext
  intro y
  apply (unrestricted ψ).injective
  exact Subtype.ext (((matches_value o hx (stratumMark A m d) he.1).2 y).trans
    ((matches_value o hx (stratumMark A m d) hg.1).2 y).symm)

omit [TopologicalSpace (TotalSpace.{u,v} o)] in
theorem continuous_classifying_map (φ : B → ↥(smoothClasses.{u,v} o))
    (h : ∀ d, HolomorphicOnStratum A hn o V d (fun b => φ b.val)) : Continuous φ := by
  let ψ := fun d (b : ↥(stratum A d)) => φ b.val
  have cont (d : ℕ) : Continuous (ψ d) := by
    let _ := baseCharts (stratumFamily A hn d) (stratum_dimension A hn d)
    exact (show ContMDiff 𝓘(ℂ,Base d) 𝓘(ℂ,V) 1 (ψ d) from h d).continuous
  exact Strata.continuous_assemble (baseDimension_locallyConstant A) ψ cont

omit [TopologicalSpace ↥(smoothClasses.{u,v} o)] in
theorem comparison_over_base (φ : B → ↥(smoothClasses.{u,v} o))
    (e : Y ≃ₜ Pullback (base o) φ)
    (h : Strata.OnStrata A (base o) (MarkedIsoOnStratum A hn o m L) φ e) :
    ∀ y, (e y).val.1 = p y := by
  intro y
  let d := A.baseDimension (p y)
  let z : ↥(p ⁻¹' stratum A d) := ⟨y,rfl⟩
  obtain ⟨l,hl,he⟩ := h d
  change (e z.val).val.1 = p z.val
  rw [he z]
  exact congrArg Subtype.val (hl.1.1 z)

end Target

/-- A universal marked family for arbitrary smooth projective curve
families. The classifying map and the biholomorphic comparison are global,
even when different open pieces have different base dimensions. -/
def ClassifiesProjectiveCurves (o : SurfaceOrientation S) (g : ℕ) : Prop :=
  let V := Fin (3*g-3) → ℂ
  let L := V × ℂ
  ∃ (_tb : TopologicalSpace ↥(smoothClasses.{u,v} o))
    (_cb : ChartedSpace V ↥(smoothClasses.{u,v} o))
    (_tt : TopologicalSpace (TotalSpace.{u,v} o))
    (_ct : ChartedSpace L (TotalSpace.{u,v} o)),
    T2Space ↥(smoothClasses.{u,v} o) ∧ IsManifold 𝓘(ℂ,V) 1 ↥(smoothClasses.{u,v} o) ∧
    T2Space (TotalSpace.{u,v} o) ∧ IsManifold 𝓘(ℂ,L) 1 (TotalSpace.{u,v} o) ∧
    ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (base.{u,v} o) ∧
    ∀ (B : Type w) [TopologicalSpace B] (Y : Type u) [TopologicalSpace Y] [T2Space Y]
      (p : Y → B) (A : SmoothProjectiveCurves p)
      (hn : ∀ t, Nonempty (CurveFiber p t)) (m : ∀ b, S ≃ₜ CurveFiber p b)
      (ρ : Y → S), (∀ b s, ρ (m b s).val = s) → (∀ d, SmoothOrientedOn A hn o m ρ d) →
      ∃! φ : B → ↥(smoothClasses.{u,v} o),
        (∀ d, HolomorphicOnStratum A hn o V d (fun b => φ b.val)) ∧
        ∃! e, Strata.OnStrata A (base o) (MarkedIsoOnStratum A hn o m L) φ e

theorem classify_by_strata {g : ℕ} (h : ClassifiesProjective.{u,v,w} o g) :
    ClassifiesProjectiveCurves.{u,v,w} o g := by
  obtain ⟨tb,cb,tt,ct,htb,hmb,htt,hmt,hp,H⟩ := h
  refine ⟨tb,cb,tt,ct,htb,hmb,htt,hmt,hp,?_⟩
  intro B _ Y _ _ p A hn m ρ inverse smooth
  let V := Fin (3*g-3) → ℂ
  let L := V × ℂ
  apply Strata.unique_classification A (base o) (HolomorphicOnStratum A hn o V)
    (MarkedIsoOnStratum A hn o m L) (markedIsoOnStratum_unique A hn o m L)
  intro d
  exact H _ _ _ (stratumFamily A hn d) d (stratum_dimension A hn d)
    (stratum_nonempty A hn d) (stratumMark A m d) (smooth d).1 (smooth d).2.1
    (fun y => ρ y.val) (fun b s => inverse b.val s) (smooth d).2.2

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
