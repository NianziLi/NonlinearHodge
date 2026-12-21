import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ConnectionTwo

/-!
# Mixed closedness and symplectic connections under base change

For a smooth two-form inducing the connection only the component with
two vertical slots is needed. Its vanishing is functorial over arbitrary
smooth maps, including base changes at a ramification point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Coupling.Global Filter
open scoped Manifold Topology ContDiff

theorem MixedClosed.pull {B D E F T S N X M : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace N] [ChartedSpace D N]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace M] [ChartedSpace F M]
    {f : X → S} {r : M → N} {u : M → X} {p : N → S}
    {Ω : Subfibrations.TwoForm E X} (h : MixedClosed T B f Ω)
    (hu : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ u) (hr : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,D) ∞ r)
    (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) (he : f ∘ u = p ∘ r) :
    MixedClosed T D r (Subfibrations.pullTwo F u Ω) := by
  intro q U ho hq y hy a v w hv hw
  have e : plot (Subfibrations.pullTwo F u Ω) q =ᶠ[𝓝 y] plot Ω (u ∘ q) := by
    filter_upwards [ho.eventually_mem hy] with z hz
    unfold plot Global.D Subfibrations.pullTwo
    rw [mfderiv_comp z ((hu _).mdifferentiableAt (by simp))
      ((hq.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))]
    rfl
  have k : f ∘ u ∘ q = p ∘ r ∘ q := congrArg (· ∘ q) he
  have d := (hr.comp_contMDiffOn hq).contMDiffAt (ho.mem_nhds hy)
  have vert (b : T) (hb : Global.D T D (r ∘ q) y b = 0) :
      Global.D T B (f ∘ u ∘ q) y b = 0 := by
    rw [k]
    unfold Global.D
    rw [mfderiv_comp y ((hp _).mdifferentiableAt (by simp))
      (d.mdifferentiableAt (by simp))]
    change Global.D D B p ((r ∘ q) y) (Global.D T D (r ∘ q) y b) = 0
    rw [hb,map_zero]
  rw [e.extDeriv_eq]
  exact h _ _ ho (hu.comp_contMDiffOn hq) y hy a v w (vert v hv) (vert w hw)

end NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Subfibrations.RestrictedMetric

open Graphs Graphs.Hamiltonian Coupling Coupling.Global Filter
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

open private reverse from NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (Ω : Subfibrations.TwoForm (B × V) X)

local notation "E" => B × V

/-- Only exterior derivatives with two vertical arguments are needed. -/
theorem preserves_of_mixed {g : FiberwiseKahlerMetric P}
    {H : Sections.RealConnection B V P.f}
    (hΩ : Subfibrations.SmoothTwo Ω) (hc : MixedClosed E B P.f Ω)
    (ind : Bochner.Induces g H (fun x => bilinear (val Ω x))) :
    PreservesFiberForm g H := by
  intro q A ha y hy r v w
  have hω := regularity_plot hΩ q.c.open_target q.inverse
  have hd := (q.coefficients ha _ (q.c.map_target hy)).1
  rw [q.c.right_inv hy] at hd
  refine (lifted_cartan y (plot Ω q.c.symm) A (q.lifted H r) r
    ((hω.1.contDiffAt (q.c.open_target.mem_nhds hy)).differentiableAt (by simp))
    (hd.differentiableAt (by simp))
    (H.mixed_lift_differentiable q.c q.forward q.inverse _ hy (r,0))
    ?_ ?_ ((q.c.open_target.eventually_mem hy).mono fun _ hz => q.projected H _ hz r)
    v w).symm.trans ?_
  · filter_upwards [q.c.open_target.eventually_mem hy] with z hz
    intro a b
    let vert (d : V) : verticalSpace B V P.f (q.c.symm z) :=
      ⟨D E E q.c.symm z (0,d), q.vertical z hz d⟩
    have e := (ind.restricts _ (vert a) (vert b)).trans
      ((q.coefficients ha _ (q.c.map_target hz)).2 (vert a) (vert b))
    change val Ω (q.c.symm z) ![D E E q.c.symm z (0,a),D E E q.c.symm z (0,b)] =
      A (q.c (q.c.symm z)) (D E E q.c (q.c.symm z) (D E E q.c.symm z (0,a))).2
        (D E E q.c (q.c.symm z) (D E E q.c.symm z (0,b))).2 at e
    rw [q.c.right_inv hz,q.direct z hz,q.direct z hz] at e
    rw [plot_eval]
    exact e
  · filter_upwards [q.c.open_target.eventually_mem hy] with z hz
    intro a
    let t := D E B P.f (q.c.symm z) (D E E q.c.symm z (r,0))
    have he : D E E q.c.symm z (q.lifted H r z) = H.lift (q.c.symm z) t := by
      have h := reverse (q.c.map_target hz) (q.fd _ (q.c.map_target hz))
        (q.idiff _ (q.c.map_source (q.c.map_target hz))) (H.lift (q.c.symm z) t)
      rw [q.c.right_inv hz] at h
      exact h
    rw [plot_eval,he]
    exact ind.orthogonal _ t ⟨_,q.vertical z hz a⟩
  · have h (a : V) : D E B (P.f ∘ q.c.symm) y (0,a) = 0 := by
      unfold D
      rw [mfderiv_comp y ((P.smooth _).mdifferentiableAt (by simp))
        (q.idiff y hy)]
      exact q.vertical y hy a
    exact hc _ _ q.c.open_target q.inverse y hy _ _ _ (h v) (h w)

theorem preserves_iff_mixed {g : FiberwiseKahlerMetric P}
    {H : Sections.RealConnection B V P.f} (hΩ : Subfibrations.SmoothTwo Ω)
    (ind : Bochner.Induces g H (fun x => bilinear (val Ω x))) :
    PreservesFiberForm g H ↔ MixedClosed E B P.f Ω :=
  ⟨fun h => h.mixed_closed ind hΩ,fun h => preserves_of_mixed P Ω hΩ h ind⟩

end NonlinearBKNMorphism.Subfibrations.RestrictedMetric
