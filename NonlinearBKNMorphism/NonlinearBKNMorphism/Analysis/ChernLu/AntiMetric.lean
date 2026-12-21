import NonlinearBKNMorphism.Analysis.ChernLu.AntiSection
import NonlinearBKNMorphism.Analysis.ChernLu.AntiLinear
import NonlinearBKNMorphism.Analysis.ChernLu.NormalSchwarz

/-!
# Normal metrics for antiholomorphic sections

Conjugation takes place in the unitary target coordinates alone.
A mirrored Chern metric computes the negative trace of the original
pullback throughout a neighborhood, preserving sectional curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Anti

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open Graphs.ComplexCoordinates
open scoped Manifold Topology ContDiff ComplexConjugate

universe u v w

section Linear

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

def mirrorR (R : Model E ≃ₗ[ℂ] Model E) : Model E ≃ₗ[ℂ] Model E where
  toFun v := mirror E (R (mirror E v))
  invFun v := mirror E (R.symm (mirror E v))
  left_inv v := by simp only [mirror_mirror,R.symm_apply_apply]
  right_inv v := by simp only [mirror_mirror,R.apply_symm_apply]
  map_add' _ _ := by simp only [map_add]
  map_smul' z v := by simp only [mirror_smul,map_smul,conj_conj]; rfl

theorem mirrorR_gram {G : Model E → Model E →L[ℝ] Model E} {y : Model E}
    {R : Model E ≃ₗ[ℂ] Model E}
    (h : ∀ a b, inner ℂ (G y a) b = inner ℂ (R a) (R b)) (v w : Model E) :
    inner ℂ (mirrorG E G (mirror E y) v) w = inner ℂ (mirrorR E R v) (mirrorR E R w) := by
  rw [mirrorG_apply,mirror_mirror]
  change _ = inner ℂ (mirror E (R (mirror E v))) (mirror E (R (mirror E w)))
  rw [mirror_inner, ← h, ← mirror_inner, mirror_mirror]

theorem mirror_diff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {f : B → Model E} {x : B} (h : At B (Model E) f x) :
    DifferentiableAt ℂ (mirrorL E ∘ f) x ∧
      ∀ v, fderiv ℂ (mirrorL E ∘ f) x v = mirror E (fderiv ℝ f x v) := by
  have hf := mdifferentiableAt_iff_differentiableAt.mp h.1
  have hd := (mirrorL E).differentiableAt.comp x hf
  have he (v : B) : fderiv ℝ (mirrorL E ∘ f) x v = mirror E (fderiv ℝ f x v) :=
    DFunLike.congr_fun ((mirrorL E).hasFDerivAt.comp x hf.hasFDerivAt).fderiv v
  have hc : DifferentiableAt ℂ (mirrorL E ∘ f) x := by
    apply differentiableAt_complex_of_real hd
    intro v
    have hi := h.2 I v
    rw [realD_model] at hi
    rw [he,he,hi,mirror_smul,conj_conj]
  refine ⟨hc,fun v => ?_⟩
  rw [(hc.hasFDerivAt.restrictScalars ℝ).fderiv] at he
  exact he v

end Linear

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    (C : A.Charts B V) (u : SmoothSection B V f)
    (hu : Lift A u)
    (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

def coord (p : P.carrier) : B → Model Y.model := mirrorL Y.model ∘ raw A u η hη p

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem coord_center (p : P.carrier) :
    coord A u η hη p (chartAt B (A.π p) (A.π p)) =
      mirror Y.model (position η hη (fiber A u p) (fiber A u p)) := by
  unfold coord
  rw [Function.comp_apply, raw_center, mirrorL_apply]

include C hu in
theorem coord_hol (p : P.carrier) (n : ℕ∞ω) :
    ContDiffAt ℂ n (coord A u η hη p) (chartAt B (A.π p) (A.π p)) := by
  have hd : ∀ᶠ x in 𝓝 (chartAt B (A.π p) (A.π p)),
      DifferentiableAt ℂ (coord A u η hη p) x :=
    (raw_near A C u hu η hη p).mono fun _ hx => (mirror_diff Y.model hx.1).1
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hd
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (show DifferentiableOn ℂ (coord A u η hη p) U from
      fun x h => (show DifferentiableAt ℂ _ _ from hU h).differentiableWithinAt)
  exact (ha _ hx).contDiffAt

variable (b : BaseFrame Ω hΩ) (g : FiberFrame η hη)

def localData (C : A.Charts B V) (hu : Lift A u) (p : P.carrier) :
    Metric (Index B) (Model Y.model) (chartAt B (A.π p) (A.π p)) where
  u := coord A u η hη p
  a := fun j x =>
    let φ := coord A u η hη p
    mirrorQ Y.model (g.Q (fiber A u p)) (φ x) (fderiv ℂ φ x (b.e (A.π p) j x))
  H := b.H (A.π p)
  G := mirrorG Y.model (g.G (fiber A u p))
  hol := coord_hol A C u hu η hη p _
  sectionHol := by
    intro j
    have hq := mirrorQ_hol Y.model (g.hol (fiber A u p))
    rw [← coord_center A u η hη p] at hq
    exact (hq.comp _ (coord_hol A C u hu η hη p 2)).clm_apply
      (((coord_hol A C u hu η hη p 3).fderiv_right (by norm_num)).clm_apply (b.hol _ j))
  smooth := b.smooth _
  value := b.value _
  orthogonal := b.orthogonal _
  flat := b.flat _
  normal := by
    rw [coord_center]
    exact mirror_normal Y.model (g.normal _)

theorem column (p : P.carrier) (i : Index B) :
    let m := localData A u Ω hΩ η hη b g C hu p
    let s := A.π p
    dir m.u (unitaryFrame Ω hΩ s i) (chartAt B s s) = m.a i (chartAt B s s) := by
  intro m s
  let x := chartAt B s s
  let φ := coord A u η hη p
  change dir φ (unitaryFrame Ω hΩ s i) x =
    mirrorQ Y.model (g.Q (fiber A u p)) (φ x) (fderiv ℂ φ x (b.e s i x))
  have he : φ x = mirror Y.model (position η hη (fiber A u p) (fiber A u p)) :=
    coord_center A u η hη p
  have hd : DifferentiableAt ℂ φ x :=
    (coord_hol A C u hu η hη p 1).differentiableAt one_ne_zero
  rw [show b.e s i x = _ from b.center s i,he,mirrorQ_apply,mirror_mirror,g.center,
    ContinuousLinearMap.id_apply,mirror_mirror,dir,(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

def columnValue (p : P.carrier) (s : S) (i : Index B) :=
  mirror Y.model (unitary η hη (sheet A u p s)
    (realD B Y.model (sheet A u p) s (unitaryFrame Ω hΩ s i)))

theorem realizes (p : P.carrier) :
    let s := A.π p
    let m := localData A u Ω hΩ η hη b g C hu p
    ∀ᶠ x in 𝓝 (chartAt B s s),
      Nonempty (Realizes m x (columnValue A u Ω hΩ η hη p ((chartAt B s).symm x))) := by
  intro s m
  let y := fiber A u p
  let φ := coord A u η hη p
  have ht := near_center (B := B) s
  have hy : Tendsto (sheet A u p) (𝓝 s) (𝓝 y) := (sheet_anti A C u hu p).1.continuousAt
  filter_upwards [b.gram s,raw_near A C u hu η hη p,
    (hy.comp ht).eventually (fiber_change η hη g y)] with x hb hx hg
  let t := (chartAt B s).symm x
  obtain ⟨L,hL,hb⟩ := hb
  obtain ⟨R,hR,hr⟩ := hg
  have hφ : φ x = mirror Y.model (position η hη y (sheet A u p t)) := rfl
  have hd := (mirror_diff Y.model hx.1).2
  have he (w : B) :
      mirrorR Y.model R (mirrorQ Y.model (g.Q y) (φ x)
        (fderiv ℂ φ x (chartD (B := B) s t w))) =
      mirror Y.model (unitary η hη (sheet A u p t)
        (realD B Y.model (sheet A u p) t w)) := by
    have de : fderiv ℂ φ x (chartD (B := B) s t w) =
        mirror Y.model (unitary η hη y (chartD (B := Y.model) y (sheet A u p t)
          (realD B Y.model (sheet A u p) t w))) :=
      (hd _).trans (congrArg (mirror Y.model) (hx.2 w))
    rw [de,hφ,mirrorQ_apply,mirror_mirror,mirror_mirror]
    change mirror Y.model (R (mirror Y.model (mirror Y.model _))) = _
    rw [mirror_mirror]
    exact congrArg (mirror Y.model) (hr _)
  refine ⟨⟨L,mirrorR Y.model R,hb,mirrorR_gram Y.model hR,?_⟩⟩
  intro i
  refine (he (unitaryFrame Ω hΩ t i)).symm.trans ?_
  rw [hL]
  simp only [map_sum, map_smul]
  rfl

variable [ContinuousConstSMul Γ P.carrier] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    (hi : Isometric Γ Y η) (H : RealConnection B V f)

def energy (s : S) := -Bochner.contraction (unitaryFrame Ω hΩ s) (sectionTwo A u η s)

include C hu hi H hη in
theorem energy_eq (p : P.carrier) :
    ∀ᶠ t in 𝓝 (A.π p),
      energy A u Ω hΩ η t = ∑ i, ‖columnValue A u Ω hΩ η hη p t i‖ ^ 2 := by
  filter_upwards [energy_near A C u hu η hη hi H p] with t ht
  unfold energy Bochner.contraction
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ht,columnValue,mirror_norm]

include hi H in
theorem energy_metric (p : P.carrier) :
    let s := A.π p
    let m := localData A u Ω hΩ η hη b g C hu p
    energy A u Ω hΩ η ∘ (chartAt B s).symm =ᶠ[𝓝 (chartAt B s s)] m.size := by
  intro s m
  filter_upwards [realizes A C u hu Ω hΩ η hη b g p,
    (near_center (B := B) s).eventually (energy_eq A C u hu Ω hΩ η hη hi H p)]
    with z hz he
  exact he.trans hz.some.size

include C hu hi H hη in
theorem energy_nonneg (s : S) : 0 ≤ energy A u Ω hΩ η s := by
  obtain ⟨p,rfl⟩ := A.onto s
  rw [(energy_eq A C u hu Ω hΩ η hη hi H p).self_of_nhds]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

include C hu hi H hη b g in
theorem energy_continuous : Continuous (energy A u Ω hΩ η) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨p,rfl⟩ := A.onto t
  let s := A.π p
  let c := chartAt B s
  let m := localData A u Ω hΩ η hη b g C hu p
  have hx : s ∈ c.source := mem_chart_source _ _
  have he : ContinuousAt (energy A u Ω hΩ η ∘ c.symm) (c s) :=
    m.smooth_size.continuousAt.congr (energy_metric A C u hu Ω hΩ η hη b g hi H p).symm
  apply (he.comp (c.continuousAt hx)).congr
  filter_upwards [c.open_source.eventually_mem hx] with z hz
  exact congrArg (energy A u Ω hΩ η) (c.left_inv hz)

end NonlinearBKNMorphism.ChernLu.Normal.Anti

