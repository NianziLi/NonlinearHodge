import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczIntegration

noncomputable section

open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK.RealGradient

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- Adding the traces for a half velocity and its complex rotation
retains exactly the anti-linear contribution to the real trace. -/
theorem half_trace (A : EndR n) :
    let X := (1/2 : ℝ) • A
    let Z := (J n).comp X
    rTrace (X.comp X) + rTrace (Z.comp Z) =
      (1/2 : ℝ) * rTrace ((antiPart A).comp A) := by
  intro X Z
  have hr : (((J n).comp A).comp (J n)).comp A =
      ((J n).comp A).comp ((J n).comp A) := rfl
  simp only [X,Z,← trCLM_apply,antiPart,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.add_comp,map_add,map_smul,smul_eq_mul,hr]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {om : Forms n Y} {u : Y → ℝ}

theorem pairing_trace (ho : Kahler om) (G : RealGradient om u)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    let W := fun z => (1/2 : ℝ) • G.W c z
    let Z := fun z => J n (W z)
    let A := fderiv ℝ W x
    let B := fderiv ℝ Z x
    rTrace (A.comp A) + rTrace (B.comp B) =
      (1/2 : ℝ) * G.pairing G (c.param x) := by
  intro W Z A B
  have hd := ((G.smooth c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
  have hW : HasFDerivAt W ((1/2 : ℝ) • fderiv ℝ (G.W c) x) x :=
    hd.hasFDerivAt.const_smul (1/2 : ℝ)
  have hZ : HasFDerivAt Z ((J n).comp ((1/2 : ℝ) • fderiv ℝ (G.W c) x)) x :=
    (J n).hasFDerivAt.comp x hW
  obtain ⟨_,_,_,he⟩ := G.pairing_divergence ho G
  dsimp only [A,B]
  rw [hW.fderiv,hZ.fderiv,(he c x hx).1]
  exact half_trace (fderiv ℝ (G.W c) x)

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK.RealGradient
end
