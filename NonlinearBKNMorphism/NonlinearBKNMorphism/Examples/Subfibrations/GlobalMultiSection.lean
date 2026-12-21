import NonlinearBKNMorphism.Examples.Subfibrations.MultiSection
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism

/-!
# The global degree of a multisection of a product

Example 5.28. We identify smooth maps over the given projection with
smooth maps to the fiber, compute the actual pullback and use the
positive volume measure of the Hermitian form on the source curve.
All identities also hold over branch points.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection

open MeasureTheory Coupling Bochner Graphs Graphs.Hamiltonian
open scoped Manifold ContDiff Topology

variable {M S Y E : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]

local instance productCharts : ChartedSpace (ℂ × E) (S × Y) := prodChartedSpace ℂ S E Y

section Product

variable (π : M → S) (u : M → Y)
    (hπ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ π)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u)

include hπ hu in
theorem smooth_graph : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × E) ∞ (graph π u) := by
  rw [modelWithCornersSelf_prod]
  exact hπ.prodMk hu

/-- Smooth maps to the product over π correspond to arbitrary smooth maps
to Y. No assumption on the differential of π is involved. -/
def graphEquiv (hπ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ π) :
    {u : M → Y // ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u} ≃
      {v : M → S × Y // ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × E) ∞ v ∧ Prod.fst ∘ v = π} where
  toFun a := ⟨graph π a.val,smooth_graph π a.val hπ a.property,rfl⟩
  invFun b := ⟨Prod.snd ∘ b.val,by
    have h : ContMDiff 𝓘(ℝ,ℂ × E) 𝓘(ℝ,E) ∞ (@Prod.snd S Y) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd
    exact h.comp b.property.1⟩
  left_inv _ := rfl
  right_inv b := Subtype.ext (funext fun y =>
    Prod.ext (congrFun b.property.2 y).symm rfl)

/-- The closed extension on the product. -/
def productForm (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    (ΩY : Subfibrations.TwoForm E Y) : Subfibrations.TwoForm (ℂ × E) (S × Y) :=
  Subfibrations.pullTwo (ℂ × E) Prod.snd ΩY

theorem smooth_second :
    ContMDiff 𝓘(ℝ,ℂ × E) 𝓘(ℝ,E) ∞ (@Prod.snd S Y) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

theorem productForm_apply (ΩY : Subfibrations.TwoForm E Y) (p : S × Y) (a b : ℂ × E) :
    Global.val (productForm S ΩY) p ![a,b] = Global.val ΩY p.2 ![a.2,b.2] := by
  have h : Global.D (ℂ × E) E Prod.snd p = ContinuousLinearMap.snd ℝ ℂ E := by
    unfold Global.D
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  rw [productForm,Global.val_pull,h]
  rfl

include hπ hu in
theorem graph_form (ΩY : Subfibrations.TwoForm E Y) :
    Subfibrations.pullTwo ℂ (graph π u) (productForm S ΩY) =
      Subfibrations.pullTwo ℂ u ΩY := by
  funext x
  apply Global.two_ext (A := ℂ)
  intro a b
  have hg := (smooth_graph π u hπ hu x).mdifferentiableAt (by simp)
  have hp := (smooth_second (S := S) (Y := Y) (E := E) (graph π u x)).mdifferentiableAt (by simp)
  have h := mfderiv_comp x hp hg
  change Global.val (Subfibrations.pullTwo ℂ (graph π u) (productForm S ΩY)) x ![a,b] =
    Global.val (Subfibrations.pullTwo ℂ u ΩY) x ![a,b]
  rw [Global.val_pull,Global.val_pull,productForm,Global.val_pull]
  exact congrArg₂ (fun p q => Global.val ΩY (u x) ![p,q]) (DFunLike.congr_fun h a).symm
    (DFunLike.congr_fun h b).symm

end Product

section Area

variable [IsManifold 𝓘(ℂ,ℂ) 1 M] [IsManifold 𝓘(ℂ,E) 1 Y]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {Ω : Subfibrations.TwoForm ℂ M} (hΩ : Subfibrations.Hermitian (baseComplex ℂ M) Ω)
    {ΩY : Subfibrations.TwoForm E Y} (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)

local instance : IsManifold 𝓘(ℝ,ℂ) ∞ M := realBaseSmooth ℂ M

omit [T2Space M] [CompactSpace M] in
include hΩ in
theorem curve_frame :
    ∃ e : M → Module.Basis (Fin 1) ℂ ℂ, Unitary Ω e ∧ ∀ α,
      wedgeDegree Ω hΩ α = degree (wedgeVolume Ω hΩ) e α := by
  suffices ∀ n, n = Module.finrank ℂ ℂ →
      ∃ e : M → Module.Basis (Fin n) ℂ ℂ, Unitary Ω e ∧ ∀ α,
        wedgeDegree Ω hΩ α = degree (wedgeVolume Ω hΩ) e α by
    exact this 1 (by simp)
  intro n hn
  subst n
  refine ⟨unitaryFrame Ω hΩ,unitaryFrame_spec Ω hΩ,fun α => ?_⟩
  rw [wedgeDegree_eq_degree hΩ (by simp), wedgeVolume_eq_metric hΩ]

omit [IsManifold 𝓘(ℂ,E) 1 Y] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
include hΩ hY in
theorem area_continuous (u : M → Y) (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u)
    {e : M → Module.Basis (Fin 1) ℂ ℂ} (he : Unitary Ω e) :
    Continuous (pulledArea u e (fun y => bilinear (Global.val ΩY y))) := by
  let τ := Subfibrations.pullTwo ℂ u ΩY
  let A (x : M) := bilinear (Global.val τ x)
  have hc := continuousForm_of_smooth (E := ℂ) (X := M) (Ω := τ)
    (Subfibrations.SmoothTwo.pull hu hY.1)
  have ha : ContinuousHermitian e := (baseMetric Ω hΩ).hermitian he
  have co : Continuous (fun x => contraction (e x) (fun a b => A x a b)) := by
    apply ha.contraction A (fun x => bilinear_isAlt _)
    intro x p q hp hq
    exact ContinuousForm.eval hc (p := id) (v := p) (w := q) hp hq
  apply co.congr
  intro x
  have hv : (fun a b => A x a b) =
      pull (bilinear (Global.val ΩY (u x))) (D (E := E) u x) :=
    funext fun a => funext fun b => Global.val_pull u ΩY x a b
  exact congrArg (contraction (e x)) hv

/-- Integration of a two-form on the Hermitian curve. The exponent
of the auxiliary Hermitian form is zero. -/
def curveIntegral (Ω : Subfibrations.TwoForm ℂ M)
    (h : Subfibrations.Hermitian (baseComplex ℂ M) Ω) (τ : Subfibrations.TwoForm ℂ M) :=
  wedgeDegree Ω h (fun x a b => Global.val τ x ![a,b])

variable [PreconnectedSpace M]

include hΩ hY in
/-- The area test with no separate regularity, unitary frame or
measure hypotheses. -/
theorem curve_degree (u : M → Y)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u)
    (hg : ∀ x a, (coefficients (E := E) u x a).IsHiggs) :
    let d := curveIntegral Ω hΩ (Subfibrations.pullTwo ℂ u ΩY)
    0 ≤ d ∧ (d = 0 ↔ ∀ x y, u x = u y) ∧
      (d = 0 ↔ ∀ x a, (coefficients (E := E) u x a).IsFlat) := by
  obtain ⟨e,he,hdeg⟩ := curve_frame hΩ
  let μ := wedgeVolume Ω hΩ
  have eq := wedgeVolume_eq_metric hΩ
  let _ : IsLocallyFiniteMeasure μ := by
    unfold μ
    rw [eq]
    exact MetricTensor.locallyFinite _ _ _
  let _ : μ.IsOpenPosMeasure := by
    unfold μ
    rw [eq]
    exact MetricTensor.openPos _ _ _
  let W (y : Y) := bilinear (Global.val ΩY y)
  have hp (y : Y) (v : E) (hv : v ≠ 0) : 0 < W y v (Complex.I • v) :=
    hY.2.2 ⟨y,v⟩ hv
  have h := example528 u μ (hu.mdifferentiable (by simp)) hg e W hp
    (area_continuous hΩ hY u hu he)
  have hform : (fun x a b => Global.val (Subfibrations.pullTwo ℂ u ΩY) x ![a,b]) =
      (fun x => pull (W (u x)) (D (E := E) u x)) :=
    funext fun x => funext fun a => funext fun b => Global.val_pull u ΩY x a b
  dsimp only [curveIntegral]
  rw [hdeg,hform]
  exact h

include hY in
omit [PreconnectedSpace M] [IsManifold 𝓘(ℂ,E) 1 Y] [IsManifold 𝓘(ℂ,ℂ) 1 M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Semipositivity on the entire curve, including critical points. -/
theorem pull_semipositive (u : M → Y)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u)
    (hg : ∀ x a, (coefficients (E := E) u x a).IsHiggs) :
    let τ := Subfibrations.pullTwo ℂ u ΩY
    Subfibrations.TypeEleven (baseComplex ℂ M) τ ∧ ∀ x (a : ℂ),
      0 ≤ Global.val τ x ![a,Complex.I • a] ∧
      (Global.val τ x ![a,Complex.I • a] = 0 ↔ D (E := E) u x a = 0) := by
  have hr := hu.mdifferentiable (by simp)
  have h := (higgs_iff_holomorphic u hr).mp hg
  have hi (x : M) (a : ℂ) :
      D (E := E) u x (Complex.I • a) = Complex.I • D (E := E) u x a := by
    let L : ℂ →L[ℂ] E := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u x
    have e : ∀ v, D (E := E) u x v = L v := real_eq_complex u h hr x
    rw [e,e,map_smul]
  have ph : Subfibrations.PseudoHolomorphic (baseComplex ℂ M) (baseComplex E Y) u := hi
  refine ⟨Subfibrations.TypeEleven.pull ph hY.2.1,?_⟩
  intro x a
  let v := D (E := E) u x a
  have eq : Global.val (Subfibrations.pullTwo ℂ u ΩY) x ![a,Complex.I • a] =
      Global.val ΩY (u x) ![v,Complex.I • v] := by
    rw [Global.val_pull]
    exact congrArg (fun w : E => Global.val ΩY (u x) ![v,w]) (hi x a)
  rw [eq]
  by_cases hv : v = 0
  · have hz : Global.val ΩY (u x) ![v,Complex.I • v] = 0 :=
      (Global.val ΩY (u x)).map_coord_zero 0 hv
    exact ⟨hz.ge,iff_of_true hz hv⟩
  · have hp : 0 < Global.val ΩY (u x) ![v,Complex.I • v] := hY.2.2 ⟨u x,v⟩ hv
    exact ⟨hp.le,iff_of_false hp.ne' hv⟩

include hΩ hY in
theorem curve_zero_iff (u : M → Y) (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u)
    (hg : ∀ x a, (coefficients (E := E) u x a).IsHiggs) :
    let τ := Subfibrations.pullTwo ℂ u ΩY
    (curveIntegral Ω hΩ τ = 0 ↔ τ = 0) ∧ (τ = 0 ↔ ∀ x, D (E := E) u x = 0) := by
  have hz : Subfibrations.pullTwo ℂ u ΩY = 0 ↔ ∀ x, D (E := E) u x = 0 := by
    constructor
    · intro h x
      apply ContinuousLinearMap.ext
      intro a
      apply ((pull_semipositive hY u hu hg).2 x a).2.mp
      rw [h]; rfl
    · intro h
      funext x
      apply Global.two_ext (A := ℂ)
      intro a b
      change Global.val (Subfibrations.pullTwo ℂ u ΩY) x ![a,b] = 0
      rw [Global.val_pull]
      exact (Global.val ΩY (u x)).map_coord_zero 0 (DFunLike.congr_fun (h x) a)
  refine ⟨?_,hz⟩
  rw [hz,(curve_degree hΩ hY u hu hg).2.1,← flat_iff_constant u (hu.mdifferentiable (by simp))]
  constructor
  · intro hf x
    apply ContinuousLinearMap.ext
    intro a
    rw [← split, (hf x a).1, (hf x a).2]
    exact add_zero (0 : E)
  · intro h x a
    simp [coefficients, Components.IsFlat, h x]

variable [IsManifold 𝓘(ℂ,ℂ) 1 S]

include hΩ hY in
/-- Example 5.28 for every holomorphic projection, ramified or not.
The exterior degree equals the integral of the actual pullback on the
curve. Flatness is equivalent to being Higgs with zero degree. -/
theorem global_example528 (π : M → S) (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (u : M → Y) (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u) :
    let d := curveIntegral Ω hΩ (Subfibrations.pullTwo ℂ (graph π u) (productForm S ΩY))
    let hg := ∀ x a, (coefficients (E := E) u x a).IsHiggs
    let hf := ∀ x a, (coefficients (E := E) u x a).IsFlat
    d = curveIntegral Ω hΩ (Subfibrations.pullTwo ℂ u ΩY) ∧
    (hg ↔ MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u) ∧ (hf ↔ ∀ x y, u x = u y) ∧
    (hg → 0 ≤ d ∧ (d = 0 ↔ ∀ x y, u x = u y)) ∧
    (hf ↔ hg ∧ d = 0) := by
  have hr := hu.mdifferentiable (by simp)
  dsimp only
  rw [graph_form π u (Suspension.real_smooth hπ) hu]
  refine ⟨rfl,higgs_iff_holomorphic u hr,flat_iff_constant u hr,?_,?_⟩
  · intro hg
    have h := curve_degree hΩ hY u hu hg
    exact ⟨h.1,h.2.1⟩
  constructor
  · intro hf
    have hg : ∀ x a, (coefficients (E := E) u x a).IsHiggs :=
      fun x a => ⟨(hf x a).2,rfl⟩
    exact ⟨hg,(curve_degree hΩ hY u hu hg).2.2.mpr hf⟩
  · exact fun h => (curve_degree hΩ hY u hu h.1).2.2.mp h.2

end Area

end NonlinearBKNMorphism.Subexamples.MultiSection
