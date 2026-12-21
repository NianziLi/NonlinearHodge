import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraIntegral

noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G J : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- Translating the spatial origin simultaneously in a scalar kernel and its source
commutes with Volterra convolution, with the time cutoff unchanged. -/
theorem volterra_shift (R : ℝ → E → E → ℝ) (T : ℝ) (u : ℝ × E → F) (a : E) (p : ℝ × E) :
    volterra (fun s x y => R s (x+a) (y+a)) T (fun q => u (q.1,q.2+a)) p =
      volterra R T u (p.1,p.2+a) := by
  have hs (z : E) : p.2 - z + a = p.2 + a - z := by
    rw [sub_eq_add_neg,add_right_comm,sub_eq_add_neg]
  simp only [volterra,hs]

/-- The same covariance holds for an arbitrary continuous bilinear pairing. -/
theorem volterraB_shift (B : G →L[ℝ] F →L[ℝ] J)
    (R : ℝ → E → E → G) (T : ℝ) (u : ℝ × E → F) (a : E) (p : ℝ × E) :
    volterraB B (fun s x y => R s (x+a) (y+a)) T (fun q => u (q.1,q.2+a)) p =
      volterraB B R T u (p.1,p.2+a) := by
  have hs (z : E) : p.2 - z + a = p.2 + a - z := by
    rw [sub_eq_add_neg,add_right_comm,sub_eq_add_neg]
  simp only [volterraB,hs]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
