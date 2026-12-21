import NonlinearBKNMorphism.Geometry.Correspondence.SmoothProjection
import NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorEvaluation

/-!
# Smoothness of the canonical extension of the relative Kähler form

Use the given vertical projector in both arguments of the relative form.
In a product chart a projected velocity is the difference of an ordinary
parameter velocity and its horizontal lift. The extension therefore has
smooth coefficients on arbitrary plots, including nonimmersive plots.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Coupling.Global Bochner
set_option maxHeartbeats 700000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IX" => 𝓘(ℝ,B × E)
local instance conRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B E P.f)

/-- The canonical two-form with zero horizontal block. -/
def connectionTwo : Subfibrations.TwoForm (B × E) X :=
  fun x => alternating (T := B × E) (connectionForm g H x)
    ((connectionForm_induces g H).alternating x)

theorem connectionTwo_induces :
    Induces g H (fun x => bilinear (val (connectionTwo g H) x)) :=
  connectionForm_induces g H

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {p : T → X} {U : Set T} {t : T}

private theorem smooth_projected_velocity (q : RelativeChart P)
    (ht : t ∈ U) (ho : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ,T) IX ∞ p U)
    (hx : p t ∈ q.c.source) (v : T) :
    ContDiffAt ℝ ∞ (fun y => (D (B × E) (B × E) q.c (p y)
      (verticalProjection H (p y) (D T (B × E) p y v)).val).2) t := by
  have d := hp.contMDiffAt (ho.mem_nhds ht)
  have e := q.forward.contMDiffAt (q.c.open_source.mem_nhds hx)
  have a := contMDiffAt_iff_contDiffAt.mp (e.comp t d)
  have b := chart_horizontal H d e v
  have r : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (q.c ∘ p) y v) t :=
    (a.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  apply (r.sub b).snd.congr_of_eventuallyEq
  filter_upwards [ho.eventually_mem ht,d.continuousAt.eventually (q.c.open_source.eventually_mem hx)]
    with y hy hy'
  have f := mfderiv_comp y (q.fd (p y) hy')
    ((hp.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at f
  let w := D T (B × E) p y v
  let L := D (B × E) (B × E) q.c (p y)
  let h : B × E := H.lift (p y) (D (B × E) B P.f (p y) w)
  change (L (w - h)).2 = (fderiv ℝ (q.c ∘ p) y v - L h).2
  rw [map_sub]
  exact congrArg (fun z : B × E => (z - L h).2) (DFunLike.congr_fun f.symm v)

theorem connectionTwo_smooth : Subfibrations.SmoothTwo (connectionTwo g H) := by
  intro n p U ho hp t ht
  obtain ⟨q,hx⟩ := RelativeChart.cover P (p t)
  obtain ⟨A,hA⟩ := g.omegaRel.smooth q.U q.e q.tr q.a q.b
  have hd := hp.contMDiffAt (ho.mem_nhds ht)
  have hq := q.forward.contMDiffAt (q.c.open_source.mem_nhds hx)
  have h := (q.coefficients hA _ hx).1.comp t (contMDiffAt_iff_contDiffAt.mp (hq.comp t hd))
  have dv := smooth_projected_velocity H q ht ho hp hx
  apply ContDiffAt.contDiffWithinAt
  refine contDiffAt_of_exterior_eval _ _ fun v => ?_
  apply ((h.clm_apply (dv (v 0))).clm_apply (dv (v 1))).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (q.c.open_source.eventually_mem hx)] with z hz
  exact (q.coefficients hA _ hz).2
    (verticalProjection H (p z) (D (Fin n → ℝ) (B × E) p z (v 0)))
    (verticalProjection H (p z) (D (Fin n → ℝ) (B × E) p z (v 1)))

end NonlinearBKNMorphism.Graphs.Hamiltonian
