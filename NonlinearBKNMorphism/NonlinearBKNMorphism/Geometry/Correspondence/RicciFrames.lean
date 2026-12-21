import NonlinearBKNMorphism.Geometry.Correspondence.RicciHamiltonian

/-!
# Independence of the auxiliary frame in the Einstein equation

After reindexing the two bases, a linear change of the source chart
identifies the two Gram matrices entry by entry. Naturality of the
Levi form then identifies the Einstein conditions.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open HarmonicMetric.DetMetric Coupling.Global Subfibrations SuspendedMetric.Kahler
open Filter
open scoped Manifold ContDiff Topology
open private real_derivative from NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler

universe u
attribute [local instance] realModel realTower realManifold
set_option maxHeartbeats 950000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  (g : SuspendedMetric.Tensor L.Y) (m : SuspendedMetric.Kahler L.Y g)
  {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (b : E ≃ₗ[ℂ] L.Y.model) (c : F ≃ₗ[ℂ] L.Y.model)

local notation "Y" => L.Y.carrier
local notation "V" => L.Y.model
local notation "J" => 𝓘(ℂ,V)
local notation "R" => 𝓘(ℝ,V)

private theorem basis_weight
    (σ : Fin (Module.finrank ℂ E) ≃ Fin (Module.finrank ℂ F)) (h : F → F → ℂ) :
    let T := (Module.finBasis ℂ E).equiv (Module.finBasis ℂ F) σ
    weight (fun v w => h (T v) (T w)) = weight h := by
  let H := Matrix.of (fun i j => h (Module.finBasis ℂ F i) (Module.finBasis ℂ F j))
  let T := (Module.finBasis ℂ E).equiv (Module.finBasis ℂ F) σ
  have he : Matrix.of (fun i j =>
      h (T (Module.finBasis ℂ E i)) (T (Module.finBasis ℂ E j))) =
      Matrix.reindex σ.symm σ.symm H := by
    ext i j
    simp only [Matrix.of_apply,T,Module.Basis.equiv_apply]
    rfl
  exact congrArg Complex.re ((congrArg Matrix.det he).trans (Matrix.det_reindex_self σ.symm H))

private def coefficientLog (φ : V → Y) (z : V) :=
  Real.log (weight (fun a w => g.eval (φ z,D V V φ z (b a),D V V φ z (b w))))

private theorem smooth_parameter {φ : V → Y} {z : V}
    (hφ : ∀ᶠ x in 𝓝 z, MDifferentiableAt J J φ x) :
    ∀ᶠ x in 𝓝 z, MDifferentiableAt R R φ x := by
  obtain ⟨O,hO,ho,hz⟩ := mem_nhds_iff.mp hφ
  have hd : MDifferentiableOn J J φ O := fun _ hx => (hO hx).mdifferentiableWithinAt
  have hs := smoothOn_of_complex ho (holomorphic_smoothOn ho hd)
  filter_upwards [ho.mem_nhds hz] with x hx using
    (hs.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)

include m in
private theorem coefficientLog_smooth {φ : V → Y} {z : V}
    (hφ : ∀ᶠ x in 𝓝 z, MDifferentiableAt J J φ x) (hi : Function.Injective (D V V φ z)) :
    ContDiffAt ℝ ∞ (coefficientLog L g b φ) z := by
  let A (x : V) : V →L[ℂ] V := mfderiv J J φ x
  have hr := smooth_parameter L hφ
  have he : ∀ᶠ x in 𝓝 z, ∀ a : V, D V V φ x a = A x a := by
    filter_upwards [hφ,hr] with x hc hd using fun a => real_derivative hc hd a
  have hj : Function.Injective (A z) := by
    intro a w e
    apply hi
    rwa [he.self_of_nhds,he.self_of_nhds]
  let H := fun (x : V) (a w : E) => g.eval (φ x,A x (b a),A x (b w))
  have hp : 0 < weight (H z) := (logVolume_pull L g m b _ hj).2
  have hs : ContDiffAt ℝ ∞ (fun x => weight (H x)) z := by
    obtain ⟨O,hO,ho,hz⟩ := mem_nhds_iff.mp hφ
    have hd : MDifferentiableOn J J φ O := fun _ hx => (hO hx).mdifferentiableWithinAt
    exact weight_smooth fun a w => (m.smooth ho φ hd (b a) (b w)).contDiffAt (ho.mem_nhds hz)
  apply (hs.log hp.ne').congr_of_eventuallyEq
  filter_upwards [he] with x hx
  simp only [coefficientLog,hx,H]

include m in
theorem reframe {l : ℝ} (ke : EinsteinFrame L g b l) : EinsteinFrame L g c l := by
  intro φ z hφ hi a w
  let σ := finCongr (b.finrank_eq.trans c.finrank_eq.symm)
  let T := (Module.finBasis ℂ E).equiv (Module.finBasis ℂ F) σ
  let A : V →L[ℂ] V := (b.symm.trans (T.trans c)).toContinuousLinearEquiv.toContinuousLinearMap
  let B : V ≃ₗ[ℂ] V := b.symm.trans (T.trans c)
  let x := B.symm z
  have hx : A x = z := B.apply_symm_apply z
  have ha (u : V) : A (B.symm u) = u := B.apply_symm_apply u
  have hb (u : E) : A (b u) = c (T u) := by
    change c (T (b.symm (b u))) = _
    rw [b.symm_apply_apply]
  have ht : Tendsto A (𝓝 x) (𝓝 z) := hx ▸ A.continuous.continuousAt
  let ψ := φ ∘ A
  have hc : ∀ᶠ y in 𝓝 x, MDifferentiableAt J J ψ y := by
    filter_upwards [ht.eventually hφ] with y hy
    exact hy.comp y (mdifferentiableAt_iff_differentiableAt.mpr A.differentiableAt)
  have hd : ∀ᶠ y in 𝓝 x, ∀ u : V, D V V ψ y u = D V V φ (A y) (A u) := by
    filter_upwards [ht.eventually (smooth_parameter L hφ)] with y hy
    have hA : MDifferentiableAt R R A y := mdifferentiableAt_iff_differentiableAt.mpr
      (A.restrictScalars ℝ).differentiableAt
    have h := mfderiv_comp y hy hA
    have hu : fderiv ℝ A y = A.restrictScalars ℝ := (A.restrictScalars ℝ).hasFDerivAt.fderiv
    rw [mfderiv_eq_fderiv,hu] at h
    exact fun u => DFunLike.congr_fun h u
  have hj : Function.Injective (D V V ψ x) := by
    intro u v he
    rw [hd.self_of_nhds,hd.self_of_nhds,hx] at he
    exact B.injective (hi he)
  have eq : coefficientLog L g b ψ =ᶠ[𝓝 x] coefficientLog L g c φ ∘ A := by
    filter_upwards [hd] with y hy
    unfold coefficientLog
    simp only [hy,hb,ψ,Function.comp_apply]
    exact congrArg Real.log (basis_weight σ (fun u v =>
      g.eval (φ (A y),D V V φ (A y) (c u),D V V φ (A y) (c v))))
  have hs : ContDiffAt ℝ ∞ (coefficientLog L g c φ) (A x) := by
    rw [hx]
    exact coefficientLog_smooth L g m c hφ hi
  have h := ke ψ x hc hj (B.symm a) (B.symm w)
  change -(4 * Real.pi)⁻¹ * levi (coefficientLog L g b ψ) x ![B.symm a,B.symm w] =
    l * (g.eval (ψ x,D V V ψ x (B.symm a),D V V ψ x (B.symm w))).im at h
  have hu : fderiv ℝ A x = A.restrictScalars ℝ := (A.restrictScalars ℝ).hasFDerivAt.fderiv
  rw [levi_congr eq,levi_pull hs A.contDiff.contDiffAt,hu,
    hd.self_of_nhds,hd.self_of_nhds,ha a,ha w,show ψ x = φ z from congrArg φ hx,hx] at h
  have he : (A.restrictScalars ℝ) ∘ ![B.symm a,B.symm w] = ![a,w] := by
    funext i
    fin_cases i
    · exact ha a
    · exact ha w
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,he] at h
  exact h

include m in
theorem frame_iff (l : ℝ) : EinsteinFrame L g b l ↔ EinsteinFrame L g c l :=
  ⟨reframe L g m b c, reframe L g m c b⟩

/-- A frame exists independently of the specified norm on the model. -/
def standardFrame : EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) ≃ₗ[ℂ] V :=
  (EuclideanSpace.equiv _ _).toLinearEquiv.trans (Module.finBasis ℂ V).equivFun.symm

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume
