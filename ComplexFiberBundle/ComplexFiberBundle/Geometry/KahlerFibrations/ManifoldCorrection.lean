import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedCorrection
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionSamples
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


namespace ProductCorrection

variable {B P F : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

open ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms (preferred)
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

variable {M N : Type} [TopologicalSpace M] [ChartedSpace B M]
    [TopologicalSpace N] [ChartedSpace F N]

theorem realTangent {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,F) f x) :
    MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,F) f x ∧
    ∀ v, tangentD ℝ B F f x (Complex.I • v) = Complex.I • tangentD ℝ B F f x v := by
  have d := (preferred h.hasMFDerivAt).restrictScalars ℝ
  have hd : HasMFDerivAt 𝓘(ℝ,B) 𝓘(ℝ,F) f x ((tangentD ℂ B F f x).restrictScalars ℝ) :=
    ⟨h.continuousAt,d.hasFDerivWithinAt⟩
  refine ⟨hd.mdifferentiableAt,fun v => ?_⟩
  have he : tangentD ℝ B F f x = (tangentD ℂ B F f x).restrictScalars ℝ := hd.mfderiv
  rw [he]
  exact map_smul (tangentD ℂ B F f x) Complex.I v

theorem ofRealTangent {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,F) f x)
    (d : ∀ v, tangentD ℝ B F f x (Complex.I • v) = Complex.I • tangentD ℝ B F f x v) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,F) f x := by
  have t : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ,B) 𝓘(ℂ,F) x f)
      (tangentD ℝ B F f x) (extChartAt 𝓘(ℂ,B) x x) := preferred h.hasMFDerivAt
  apply mdifferentiableAt_of_complex_realChartDerivative h.continuousAt t.differentiableAt
  rw [t.fderiv]
  exact d

theorem vectorD {f : B → P} {x : B} :
    tangentD ℝ B P f x = fderiv ℝ f x := by
  unfold tangentD
  rw [mfderiv_eq_fderiv]
  rfl

def dBase (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {N : Type} [TopologicalSpace N] [ChartedSpace F N]
    (h : B × P → N) (z : B × P) :=
  tangentD ℝ B F (fun t => h (t,z.2)) z.1

def dParam (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {N : Type} [TopologicalSpace N] [ChartedSpace F N]
    (h : B × P → N) (z : B × P) :=
  tangentD ℝ P F (fun t => h (z.1,t)) z.2

theorem dBase_eq {h : B × P → N} {z : B × P}
    (hs : MDifferentiableAt 𝓘(ℝ,B × P) 𝓘(ℝ,F) h z) (v : B) :
    dBase F h z v = tangentD ℝ (B × P) F h z (v,0) := by
  have i : HasFDerivAt (fun t => (t,z.2)) (ContinuousLinearMap.inl ℝ B P) z.1 :=
    (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have a := Axes.chain (f := fun t => (t,z.2)) hs i.differentiableAt.mdifferentiableAt v
  rw [vectorD,i.fderiv] at a
  exact a.symm

theorem dParam_eq {h : B × P → N} {z : B × P}
    (hs : MDifferentiableAt 𝓘(ℝ,B × P) 𝓘(ℝ,F) h z) (v : P) :
    dParam F h z v = tangentD ℝ (B × P) F h z (0,v) := by
  have i : HasFDerivAt (fun t => (z.1,t)) (ContinuousLinearMap.inr ℝ B P) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2)
  have a := Axes.chain (f := fun t => (z.1,t)) hs i.differentiableAt.mdifferentiableAt v
  rw [vectorD,i.fderiv] at a
  exact a.symm

/-- A single gauge killing all horizontal defects gives actual
holomorphic maps into the target manifold. -/
theorem graphHol {h : B × P → N} {u : B → P} {s : B}
    (hs : MDifferentiableAt 𝓘(ℝ,B × P) 𝓘(ℝ,F) h (s,u s))
    (hp : MDifferentiableAt 𝓘(ℂ,P) 𝓘(ℂ,F) (fun p => h (s,p)) (u s))
    (hu : DifferentiableAt ℝ u s)
    (hd : ∀ v, dBase F h (s,u s) (Complex.I • v) - Complex.I • dBase F h (s,u s) v +
      dParam F h (s,u s) (defect u s v) = 0) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,F) (fun t => h (t,u t)) s := by
  let g := fun t => (t,u t)
  have hg : HasFDerivAt g ((ContinuousLinearMap.id ℝ B).prod (fderiv ℝ u s)) s :=
    (hasFDerivAt_id (𝕜 := ℝ) s).prodMk hu.hasFDerivAt
  have d (v : B) : tangentD ℝ B F (h ∘ g) s v =
      dBase F h (s,u s) v + dParam F h (s,u s) (fderiv ℝ u s v) := by
    rw [← Axes.chain (f := g) hs hg.differentiableAt.mdifferentiableAt,
      vectorD,hg.fderiv,dBase_eq hs,dParam_eq hs,← map_add,Prod.mk_add_mk,add_zero,zero_add]
    rfl
  refine ofRealTangent (f := h ∘ g) (hs.comp s hg.differentiableAt.mdifferentiableAt) ?_
  intro v
  have e (z) : dParam F h (s,u s) (Complex.I • z) = Complex.I • dParam F h (s,u s) z :=
    (realTangent hp).2 z
  have t := hd v
  rw [defect,map_sub,e,sub_add_sub_comm,← smul_add] at t
  rw [d,d]
  exact sub_eq_zero.mp t

end ProductCorrection
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
