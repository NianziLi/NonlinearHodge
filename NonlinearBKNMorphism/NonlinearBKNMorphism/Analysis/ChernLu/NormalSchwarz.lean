import NonlinearBKNMorphism.Analysis.ChernLu.NormalFrames
import NonlinearBKNMorphism.Analysis.ChernLu.NormalPullback
import NonlinearBKNMorphism.Analysis.ChernLu.NormalKahler
import NonlinearBKNMorphism.Analysis.Schwarz.Integrated

/-!
# Relative Schwarz estimates for holomorphic sections of a suspension

The trace, form, and fixed point conclusions for the given Hermitian
metrics. The two curvature tests are expressed in normal holomorphic
frames obtained from the forms.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff ComplexConjugate

universe u v w

section Curvature

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M]
    (Ω : Subfibrations.TwoForm E M) (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

/-- The normal-coordinate matrix for −iΛF on the cotangent bundle. -/
def cotangentBound (μ : ℝ) :=
  ∀ s, Frame.LowerBound (BaseFrame.cotangent Ω hΩ (canonicalBase Ω hΩ) s) μ

/-- The curvature test −2⟨F(v,v̄)w,w⟩ ≥ κ |v|² |w|². -/
def bisectionalBound (κ : ℝ) :=
  ∀ y v w, κ * ‖v‖ ^ 2 * ‖w‖ ^ 2 ≤ FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) y v w

/-- The sectional curvature test −⟨F(v,v̄)v,v⟩ ≥ κ |v|⁴. -/
def sectionalBound (κ : ℝ) :=
  ∀ y v, κ * ‖v‖ ^ 4 ≤ FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) y v v / 2

theorem curvature_identity (hd : Subfibrations.ClosedTwo Ω) (y : M) (r v : Model E) :
    FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) y r v =
      2 * (Kahler.rawTensor Ω hΩ hd y).K r v :=
  Kahler.raw_fiberTerm_eq Ω hΩ hd y r v

theorem sectional_test (hd : Subfibrations.ClosedTwo Ω) {κ : ℝ}
    (hc : sectionalBound Ω hΩ κ) (y : M) (v : Model E) :
    κ * ‖v‖ ^ 4 ≤ (Kahler.rawTensor Ω hΩ hd y).K v v := by
  have h := hc y v
  rw [curvature_identity Ω hΩ hd] at h
  exact h.trans_eq (by ring)

end Curvature

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

variable (H : RealConnection B V f) (C : A.Charts B V) (hH : A.Parallel H)
    (u : Suspension.HolomorphicSections B V f)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

variable [ContinuousConstSMul Γ P.carrier] (hi : Isometric Γ Y η)
    {μ κ : ℝ} (hd : Subfibrations.ClosedTwo η)

include C hH hη hi in
/-- Theorem 3.19. Both bounds are on the base and the vanishing
conclusion concerns the original horizontal distribution. -/
theorem schwarz_section (hM : CompactSpace S ∨ Schwarz.OmoriYau (unitaryFrame Ω hΩ))
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : bisectionalBound η hη κ) :
    FormBound A u Ω hΩ η (κ⁻¹ * μ) ∧ (μ = 0 → IsFlat u.val H) := by
  obtain ⟨h,hz⟩ := hermitian_schwarz A H C hH u Ω hΩ η hη hi hM hm hb hk hc
  exact ⟨form_bound A H C hH u Ω hΩ η hη hi h,hz⟩

section Flatness

variable (hS : CompactSpace S)
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ μ)
    (hk : 0 ≤ κ) (hc : sectionalBound η hη κ) (hpos : 0 < μ + κ)

include C hH hi hd hS hm hb hk hc hpos in
theorem flat_section : IsFlat u.val H :=
  flat_of_metrics A H C hH u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) hi
    (Kahler.rawTensor η hη hd) (curvature_identity η hη hd) hS hm hb hk
    (sectional_test η hη hd hc) hpos

variable [PreconnectedSpace P.carrier]

/-- Evaluation and descent in Corollary 3.22, with a closed fiber
form and the two curvature bounds. -/
def sectionEquivFixed (hH : A.Parallel H) (hi : Isometric Γ Y η)
    (hd : Subfibrations.ClosedTwo η) (hS : CompactSpace S)
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ μ)
    (hk : 0 ≤ κ) (hc : sectionalBound η hη κ) (hpos : 0 < μ + κ) (p₀ : P.carrier) :
    Suspension.HolomorphicSections B V f ≃ MulAction.fixedPoints Γ Y.carrier :=
  metricFixedPoints A H C Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) hH hi
    (Kahler.rawTensor η hη hd) (curvature_identity η hη hd) hS hm hb hk
    (sectional_test η hη hd hc) hpos p₀

theorem sectionEquivFixed_apply (p₀ : P.carrier) :
    (sectionEquivFixed A H C Ω hΩ η hη hH hi hd hS hm hb hk hc hpos p₀ u).val =
      A.read p₀ (u.val.map (A.π p₀)) := rfl

theorem sectionEquivFixed_symm_apply (y : MulAction.fixedPoints Γ Y.carrier) (p₀ p : P.carrier) :
    ((sectionEquivFixed A H C Ω hΩ η hη hH hi hd hS hm hb hk hc hpos p₀).symm y).val.map
      (A.π p) = A.display p y.val :=
  A.descend_apply ⟨fun _ => y.val,fun γ _ => (y.property γ).symm⟩ p

include C hH hi hd hS hm hb hk hc hpos in
theorem exists_section_iff_fixed (p₀ : P.carrier) :
    Nonempty (Suspension.HolomorphicSections B V f) ↔ Nonempty (MulAction.fixedPoints Γ Y.carrier) :=
  (sectionEquivFixed A H C Ω hΩ η hη hH hi hd hS hm hb hk hc hpos p₀).nonempty_congr

end Flatness

section Rank

private theorem rank_columns {E F G ι : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    (e : Module.Basis ι ℂ E) (U : F ≃ₗ[ℂ] G) (L : E →ₗ[ℂ] F) :
    Module.finrank ℂ (LinearMap.range L) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i => U (L (e i))))) := by
  let R := U.toLinearMap.comp L
  have h : Set.range (fun i => U (L (e i))) = R '' Set.range e := Set.range_comp R e
  rw [h, ← Submodule.map_span, e.span_eq, ← LinearMap.range_eq_map, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ U.injective _).finrank_eq

/-- The maximum rank is taken on the complex vertical differential. -/
def verticalRank : ℕ := ⨆ p, Module.finrank ℂ (LinearMap.range (A.complexColumn H C hH u p))

def metricAtlas (hH : A.Parallel H) (hi : Isometric Γ Y η) :=
  sectionAtlas A H C u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) hH hi

theorem rank_at (p : P.carrier) :
    Module.finrank ℂ (LinearMap.range (A.complexColumn H C hH u p)) =
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range ((metricAtlas A H C u Ω hΩ η hη hH hi).v (A.π p)))) := by
  let s := A.π p
  let q := (A.onto s).choose
  have hq : A.π q = s := (A.onto s).choose_spec
  obtain ⟨R,_,hR⟩ := lift_isometry A H C hH u η hη hi p q hq.symm
  let U := (unitary η hη (onFiber A u p)).toLinearEquiv.trans R
  have h (i : Index B) :
      (metricAtlas A H C u Ω hΩ η hη hH hi).v s i =
        U (A.complexColumn H C hH u p (unitaryFrame Ω hΩ s i)) :=
    (coefficients_lift A H C hH u Ω hΩ η hη (canonicalBase Ω hΩ)
      (canonicalFiber η hη) s q hq i).trans (hR _).symm
  rw [show (metricAtlas A H C u Ω hΩ η hη hH hi).v (A.π p) = _ from funext h]
  exact rank_columns (unitaryFrame Ω hΩ s) U (A.complexColumn H C hH u p)

theorem verticalRank_eq :
    verticalRank A H C hH u =
      Schwarz.maxRank (metricAtlas A H C u Ω hΩ η hη hH hi).v := by
  unfold verticalRank Schwarz.maxRank
  apply congrArg sSup
  ext n
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨A.π p,(rank_at A H C hH u Ω hΩ η hη hi p).symm⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨p,rfl⟩ := A.onto s
    exact ⟨p,rank_at A H C hH u Ω hΩ η hη hi p⟩

include hΩ hη hi in
theorem rank_zero : verticalRank A H C hH u = 0 ↔ IsFlat u.val H := by
  rw [verticalRank_eq A H C hH u Ω hΩ η hη hi, Schwarz.maxRank_eq_zero]
  constructor
  · exact flat_of_zero A H C hH u Ω hΩ η hη
      (sectionAtlas_expresses A H C u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) hH hi)
  · intro h s i
    let p := (A.onto s).choose
    refine (coefficients_lift A H C hH u Ω hΩ η hη (canonicalBase Ω hΩ)
      (canonicalFiber η hη) s p (A.onto s).choose_spec i).trans ?_
    have he : A.column H u.val p (unitaryFrame Ω hΩ s i) = 0 := by
      change mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) (u.val.map (A.π p))
        (realDerivative u.val H (A.π p) (unitaryFrame Ω hΩ s i)).val = 0
      rw [h (A.π p)]
      exact map_zero _
    rw [he, map_zero]

omit [ContinuousConstSMul Γ P.carrier] in
theorem verticalRank_le : verticalRank A H C hH u ≤ Module.finrank ℂ B := by
  by_cases hp : Nonempty P.carrier
  · exact ciSup_le fun p => (A.complexColumn H C hH u p).finrank_range_le
  · let _ : IsEmpty P.carrier := not_nonempty_iff.mp hp
    simp [verticalRank]

end Rank

section Royden

include hd in
theorem royden_identity :
    let a := metricAtlas A H C u Ω hΩ η hη hH hi
    Schwarz.ChernLu (unitaryFrame Ω hΩ) a.v a.grad a.base
      (fun s r v => -(Kahler.rawTensor η hη hd (onFiber A u (A.onto s).choose)).K r v) := by
  intro a
  have he : (fun s r v => -a.fiber s r v / 2) =
      (fun s r v => -(Kahler.rawTensor η hη hd (onFiber A u (A.onto s).choose)).K r v) := by
    funext s r v
    unfold a metricAtlas
    rw [sectionAtlas_curvature, curvature_identity η hη hd]
    ring
  exact he ▸ a.identity

include C hH hi hd in
/-- Theorem 3.21, including the rank at the zeros of the differential. -/
theorem royden_section (hM : CompactSpace S ∨ Schwarz.OmoriYau (unitaryFrame Ω hΩ))
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ)
    (hr : 0 < verticalRank A H C hH u) :
    let d := verticalRank A H C hH u
    FormBound A u Ω hΩ η (μ * d / (κ * (d + 1))) := by
  let _ := Suspension.realCharts B S
  intro d
  let a := metricAtlas A H C u Ω hΩ η hη hH hi
  have hd' : ∀ s, Module.finrank ℂ (Submodule.span ℂ (Set.range (a.v s))) ≤ d := by
    intro s
    exact (Schwarz.rank_le a.v s).trans_eq (verticalRank_eq A H C hH u Ω hΩ η hη hi).symm
  have h := relativeYauRoyden (unitaryFrame Ω hΩ) a.v
    (fun s => Kahler.rawTensor η hη hd (onFiber A u (A.onto s).choose))
    hM a.smooth_energy (royden_identity A H C hH u Ω hΩ η hη hi hd)
    a.grad_nonneg hm (a.base_bound hb) hk (fun _ => sectional_test η hη hd hc _) hr hd'
  exact form_bound A H C hH u Ω hΩ η hη hi
    (estimates A H C hH u Ω hΩ η hη hi
      (sectionAtlas_expresses A H C u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) hH hi) h)

end Royden

section Integrated
open MeasureTheory

/-- The pullback of the total two-form as a real bilinear map. -/
def sectionTwo (s : S) (v w : B) : ℝ :=
  val (Subfibrations.pullTwo B u.val.map (totalForm A η (B := B) (V := V))) s ![v,w]

def sectionEnergy (s : S) : ℝ :=
  Bochner.contraction (unitaryFrame Ω hΩ s) (sectionTwo A u η s)

theorem sectionEnergy_eq :
    sectionEnergy A u Ω hΩ η = Schwarz.energy (metricAtlas A H C u Ω hΩ η hη hH hi).v := by
  funext s
  obtain ⟨p,rfl⟩ := A.onto s
  unfold sectionEnergy Bochner.contraction sectionTwo
  simp only [section_form A H C hH u η hη hi]
  exact pull_trace A H C hH u Ω hΩ η hη hi
    (sectionAtlas_expresses A H C u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) hH hi) p

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

theorem sectionDegree_eq (hn : 0 < Module.finrank ℂ B) :
    wedgeDegree Ω hΩ (sectionTwo A u η) = Bochner.degree (wedgeVolume Ω hΩ) (unitaryFrame Ω hΩ)
      (Schwarz.pulledForm (unitaryFrame Ω hΩ) (metricAtlas A H C u Ω hΩ η hη hH hi).v) := by
  rw [wedgeDegree_eq_degree hΩ hn, ← wedgeVolume_eq_metric hΩ]
  unfold Bochner.degree
  simp_rw [Schwarz.pulled_trace, ← sectionEnergy_eq A H C hH u Ω hΩ η hη hi]
  rfl

variable [CompactSpace S] [T2Space S]

include C hH hi hd in
/-- The integral bounds in Theorem 3.21 with the genuine measure of
Ωⁿ and degree obtained by integrating the exterior product. -/
theorem royden_integrated (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ)
    (hr : 0 < verticalRank A H C hH u) :
    let d := verticalRank A H C hH u
    let n := Module.finrank ℂ B
    let ν := wedgeVolume Ω hΩ
    (∫ s, sectionEnergy A u Ω hΩ η s ∂ν) ≤ μ * d / (κ * (d + 1)) * ν.real Set.univ ∧
    0 ≤ wedgeDegree Ω hΩ (sectionTwo A u η) ∧
    wedgeDegree Ω hΩ (sectionTwo A u η) ≤ μ * d / (κ * n * (d + 1)) * ν.real Set.univ := by
  intro d n ν
  let a := metricAtlas A H C u Ω hΩ η hη hH hi
  have hn : 0 < n := hr.trans_le (verticalRank_le A H C hH u)
  have hd' : ∀ s, Module.finrank ℂ (Submodule.span ℂ (Set.range (a.v s))) ≤ d := by
    intro s
    exact (Schwarz.rank_le a.v s).trans_eq (verticalRank_eq A H C hH u Ω hΩ η hη hi).symm
  let _ : IsLocallyFiniteMeasure ν := by
    unfold ν
    rw [wedgeVolume_eq_metric hΩ]
    exact (baseMetric Ω hΩ).locallyFinite _ _
  rw [sectionEnergy_eq A H C hH u Ω hΩ η hη hi,
    sectionDegree_eq A H C hH u Ω hΩ η hη hi hn]
  exact Schwarz.integratedRoyden (unitaryFrame Ω hΩ) a.v ν
    (fun s => Kahler.rawTensor η hη hd (onFiber A u (A.onto s).choose))
    hn a.smooth_energy (royden_identity A H C hH u Ω hΩ η hη hi hd)
    a.grad_nonneg hm (a.base_bound hb) hk (fun _ => sectional_test η hη hd hc _) hr hd'

end Integrated

end NonlinearBKNMorphism.ChernLu.Normal

