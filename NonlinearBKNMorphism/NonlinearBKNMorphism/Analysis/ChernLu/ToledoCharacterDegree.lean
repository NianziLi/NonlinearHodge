import NonlinearBKNMorphism.Analysis.ChernLu.ToledoCharacter

/-!
# The Toledo integral via the curvature of a character

Pull back the local homogeneous lift to a chart of the base and take
the scalar connection form from its left logarithmic derivative. The
curvature calculation shows descent and identifies its normalized
Chern–Weil integral with the invariant of the path quotient.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Schwarz NonlinearHodge.PaperGeometry
open Coupling.Global (val)
open Coupling.Global (D)
open scoped Manifold ContDiff Topology

variable {G E Y V B S : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace S] [ChartedSpace B S]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,B) ∞ S]

namespace ToledoCharacter
variable {η : Subfibrations.TwoForm V Y} (H : ToledoCharacter G E η)

def liftAt (f : S → Y) (s : S) : B → G :=
  (H.localLift (f s)).choose ∘ (f ∘ (chartAt B s).symm)

def form (f : S → Y) (s : S) (v w : B) : ℝ :=
  H.curvature (H.liftAt (B := B) f s) (chartAt B s s)
    (D B B (chartAt B s) s v) (D B B (chartAt B s) s w)

theorem form_eq {f : S → Y} {s : S} (hf : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ f s)
    (v w : B) : H.form f s v w = -H.q * val η (f s) ![D B V f s v,D B V f s w] := by
  let c := chartAt B s
  let σ := (H.localLift (f s)).choose
  let g := f ∘ c.symm
  have hs := mem_chart_source B s
  have he : g (c s) = f s := congrArg f (c.left_inv hs)
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm (c s) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,B)) (x := s)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hs))
  have hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ g (c s) :=
    ContMDiffAt.comp (c s) (by rw [c.left_inv hs]; exact hf) hc
  have hd (u : B) : D B V g (c s) (D B B c s u) = D B V f s u := by
    have eq : g ∘ c =ᶠ[𝓝 s] f :=
      (c.open_source.eventually_mem hs).mono fun _ hx => congrArg f (c.left_inv hx)
    have h := eq.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,V))
    rw [mfderiv_comp s (hg.mdifferentiableAt (by simp))
      ((mdifferentiable_chart _).mdifferentiableAt hs)] at h
    exact DFunLike.congr_fun h u
  have hs₁ : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ (g (c s)) := by
    rw [he]
    exact (H.localLift (f s)).choose_spec.1
  have hs₂ : H.π ∘ σ =ᶠ[𝓝 (g (c s))] id := by
    rw [he]
    exact (H.localLift (f s)).choose_spec.2
  change H.curvature (σ ∘ g) (c s) (D B B c s v) (D B B c s w) = _
  rw [H.curvature_lift hg hs₁ hs₂,hd,hd,he]

end ToledoCharacter

namespace General.Representation

universe u
attribute [local instance] quotientUnderlying
variable {K : PointedBase.{u}} (L : Representation K)
    (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    (H : ToledoCharacter G E η) (u : SmoothSections L)

local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

def characterForm (s : K.S.carrier) (v w : K.S.model) : ℝ :=
  H.form (Anti.sheet (suspension L) u ((suspension L).onto s).choose) s v w

include hp hη in
theorem characterForm_sheet (p : PathCover K) (v w : K.S.model) :
    H.form (Anti.sheet (suspension L) u p) ((D K).π p) v w =
      -H.q * Anti.sectionTwo (suspension L) u η ((D K).π p) v w := by
  let A := suspension L
  let C := holCharts L
  let R := ProductLift.connection A C (L.project_smooth (D K))
  have hr : ContMDiffAt 𝓘(ℝ,K.S.model × L.Y.model) 𝓘(ℝ,L.Y.model) ∞ (A.read p)
      (u.map (A.π p)) := by
    apply smooth_of_germ
    filter_upwards [(L.chart (D K) p).open_source.eventually_mem
        (show u.map (A.π p) ∈ (L.chart (D K) p).source by
          change L.project (D K) (u.map (A.π p)) ∈ (D K).sheet p
          rw [u.right]
          exact (D K).sheet_center p)] with x hx
    exact coord_hol L p x hx
  have hf := hr.comp _ (u.smooth (A.π p))
  have ht := (Anti.pull_near A C u η hη (isometric L hp) R p).self_of_nhds v w
  exact (H.form_eq hf v w).trans (congrArg (-H.q * ·) ht.symm)

include hp hη in
theorem characterForm_eq :
    characterForm L η H u = fun s v w => -H.q * Anti.sectionTwo (suspension L) u η s v w := by
  funext s v w
  let p := ((suspension L).onto s).choose
  have he : (D K).π p = s := ((suspension L).onto s).choose_spec
  have h := characterForm_sheet L η hη hp H u p v w
  rw [he] at h
  exact h

variable [CompactSpace K.S.carrier]
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]

/-- The degree of the character via its unitary connection. -/
def characterDegree : ℝ :=
  -(2 * Real.pi)⁻¹ * wedgeDegree Ω hΩ (characterForm L η H u)

omit [CompactSpace K.S.carrier] in
include hp hη in
theorem characterDegree_eq (hn : Module.finrank ℂ K.S.model = 1) :
    characterDegree L Ω hΩ η H u = H.q * number L Ω hΩ η u := by
  let α := Subfibrations.pullTwo K.S.model u.map
    (totalForm (suspension L) η (B := K.S.model) (V := L.Y.model))
  have e : wedgeDegree Ω hΩ (characterForm L η H u) = twoDegree Ω hΩ (-H.q • α) := by
    rw [characterForm_eq L η hη hp]
    rfl
  rw [characterDegree,e,twoDegree_smul Ω hΩ (by rw [hn]; decide)]
  change -(2 * Real.pi)⁻¹ * (-H.q * twoDegree Ω hΩ α) =
    H.q * ((2 * Real.pi)⁻¹ * twoDegree Ω hΩ α)
  ring

include hp hd hη in
theorem character_toledo [ContractibleSpace L.Y.carrier] (hn : Module.finrank ℂ K.S.model = 1) :
    characterDegree L Ω hΩ η H u / H.q = toledoInvariant L Ω hΩ η := by
  rw [characterDegree_eq L Ω hΩ η hη hp H u hn,toledo_compute L Ω hΩ η hη hp hd hn]
  exact mul_div_cancel_left₀ _ H.positive.ne'

end General.Representation
end NonlinearBKNMorphism.ChernLu.Normal
