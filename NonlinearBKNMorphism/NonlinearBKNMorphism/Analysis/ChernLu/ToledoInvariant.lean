import NonlinearBKNMorphism.Analysis.ChernLu.SmoothRetraction
import NonlinearBKNMorphism.Analysis.ChernLu.GeneralToledo
import NonlinearBKNMorphism.Cohomology.Sections.PowerClass

/-!
# The invariant of a representation with contractible fiber

The smooth section used to compute the number exists for every
representation considered here. It is obtained from a continuous
homotopy inverse by smoothing in local product charts. The zero-th
power of the base form then gives independence of the base metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.General.Representation

open Filter Bochner Schwarz NonlinearHodge.PaperGeometry
open MeasureTheory
open scoped Manifold Topology ContDiff

universe u

attribute [local instance] quotientUnderlying

variable {K : PointedBase.{u}} (L : Representation K)

local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

private theorem branch_smooth (p : PathCover K) {s : K.S.carrier} (hs : s ∈ (D K).sheet p) :
    ContMDiffAt 𝓘(ℝ,K.S.model) 𝓘(ℝ,K.S.model) ∞ ((D K).branch p) s := by
  let q := (D K).branch p s
  have h : ContMDiffAt 𝓘(ℝ,K.S.model) 𝓘(ℝ,K.S.model) ∞ ((D K).branch q)
      ((D K).π q) := (D K).local_smooth q
  rw [show (D K).π q = s from (D K).sheet_proj hs] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [((D K).sheet_continuous hs).eventually ((D K).left q),
    ((D K).sheet_open p).eventually_mem hs] with t ht ht'
  exact ht.symm.trans (congrArg ((D K).branch q) ((D K).sheet_proj ht'))

private def retractionAt (p : PathCover K) :
    Smoothing.Retraction K.S.model (K.S.model × L.Y.model) (L.project (D K)) ((D K).π p) where
  U := (D K).sheet p
  opened := (D K).sheet_open p
  center := (D K).sheet_center p
  Q z := L.point (D K) ((D K).branch p z.1) (L.coord (D K) p z.2)
  smooth s hs x hx := by
    have hu : ContMDiffAt 𝓘(ℝ,K.S.model × L.Y.model) 𝓘(ℝ,L.Y.model) ∞
        (L.coord (D K) p) x := by
      apply smooth_of_germ
      filter_upwards [(L.chart (D K) p).open_source.eventually_mem hx] with y hy
      exact coord_hol L p y hy
    exact (L.point_smooth (D K) _).comp (s,x)
      (((branch_smooth p hs).comp (s,x) contMDiffAt_fst).prodMk
        (hu.comp (s,x) contMDiffAt_snd))
  projects s hs x _ := (L.project_point (D K) _ _).trans ((D K).sheet_proj hs)
  fixed s hs x hx := by
    change L.point (D K) ((D K).branch p s) (L.coord (D K) p x) = x
    rw [← hx]
    exact (L.frame (D K) p).left_inv (show L.project (D K) x ∈ (D K).sheet p by rwa [hx])

variable [CompactSpace K.S.carrier] [ContractibleSpace L.Y.carrier]

/-- A smooth section exists even before any holomorphic or
antiholomorphic equivariant map is given. -/
theorem smooth_sections_nonempty : Nonempty (SmoothSections L) := by
  obtain ⟨e,_,he⟩ := homotopy_equivalence L
  have ha (s : K.S.carrier) :
      Nonempty (Smoothing.Retraction K.S.model (K.S.model × L.Y.model)
        (L.project (D K)) s) := by
    obtain ⟨p,rfl⟩ := PathCover.surjective K s
    exact ⟨retractionAt L p⟩
  obtain ⟨u,hu,hs⟩ := Smoothing.smooth_section (L.continuous_project (D K))
    (fun s => Classical.choice (ha s)) e.invFun.continuous he
  exact ⟨⟨u,hu,hs⟩⟩

variable (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]
    (hn : Module.finrank ℂ K.S.model = 1)

/-- The normalized degree of a smooth section of the quotient.
Section and metric independence are proved below. -/
def toledoInvariant : ℝ :=
  number L Ω hΩ η (Classical.choice (smooth_sections_nonempty L))

include hp hd hn hη in
theorem toledo_compute (u : SmoothSections L) :
    number L Ω hΩ η u = toledoInvariant L Ω hΩ η :=
  number_eq_of_contractible L Ω hΩ η hη hp hd hn u _

include hp hd hn hη in
theorem toledo_unique :
    ∃! τ : ℝ, ∀ v, number L Ω hΩ η v = τ := by
  refine ⟨_,toledo_compute L Ω hΩ η hη hp hd hn,fun τ h => ?_⟩
  exact (h (Classical.choice (smooth_sections_nonempty L))).symm

include hp hd hn hη in
theorem toledo_metric_independent
    (Ψ : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΨ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ψ) :
    toledoInvariant L Ω hΩ η = toledoInvariant L Ψ hΨ η := by
  let u := Classical.choice (smooth_sections_nonempty L)
  have h₀ : 0 < Module.finrank ℂ K.S.model := by rw [hn]; decide
  have h₁ : ExactPowerChange Ω Ψ (Module.finrank ℂ K.S.model - 1) := by
    rw [hn]
    trivial
  have hs : Subfibrations.SmoothTwo (totalForm (suspension L) η (B := K.S.model)
      (V := L.Y.model)) := total_smooth (suspension L) (ProductLift.connection (suspension L)
    (holCharts L) (L.project_smooth (D K))) (holCharts L) η hη (isometric L hp)
  have hc : Subfibrations.ClosedTwo (totalForm (suspension L) η (B := K.S.model)
      (V := L.Y.model)) := quotient_closed L η hη hp hd
  have e := twoDegree_eq_of_power_change hΩ hΨ (hs.pull u.smooth) (hc.pull u.smooth) h₀ h₁
  exact congrArg ((2 * Real.pi)⁻¹ * ·) e

end NonlinearBKNMorphism.ChernLu.Normal.General.Representation
