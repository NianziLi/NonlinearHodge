import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P S G E Z F ι η : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas P E S G ι} {H : Charts G Z η} {e : η}
    {w : FixedTensor ι E Z} {i : ι} {x : E}

section

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {J : B × E → E →L[ℝ] E} {Φ : B × E → E →L[ℝ] Z}
    {b v : B} {W : E → E} {z : B × E → F} {a : B × F → F →L[ℂ] Z}

private theorem fiber_derivative (h : Adapted J Φ b x v W z a)
    (dj : DifferentiableAt ℝ J (b,x)) (dp : DifferentiableAt ℝ Φ (b,x)) (u r : E) :
    fderiv ℝ Φ (b,x) (0,J (b,x) u) r + Φ (b,x) (fderiv ℝ J (b,x) (0,r) u) =
      Complex.I • fderiv ℝ Φ (b,x) (0,u) r := by
  have he : ((0 : B), fderiv ℝ z (b,x) (0,J (b,x) u)) =
      Complex.I • ((0 : B),fderiv ℝ z (b,x) (0,u)) :=
    Prod.ext (smul_zero _).symm (h.2.2.2.2.self_of_nhds u).1
  have mixed (v : E) : ds z (b,x) (0,v) r = ds z (b,x) (0,r) v :=
    symD h.1 (0,v) (0,r)
  rw [verticalPhi h dp,verticalPhi h dp,(h.2.2.2.2.self_of_nhds _).2,
    verticalJ h dj,mixed,mixed u]
  dsimp only
  rw [he,map_smul,smul_apply,map_sub,map_smul,smul_add]
  abel

end

/-- The spatial Cauchy–Riemann identity on one fixed fiber, in arbitrary
real coordinates on the principal bundle. The derivative of the varying
complex structure accounts for the derivative of the test vector. -/
theorem fiber_form_derivative (h : fixedPair A H e F w) (hx : x ∈ (A.c i).target)
    (u r : E) :
    w.Φ i x (w.J i x u) = Complex.I • w.Φ i x u ∧
    fderiv ℝ (w.Φ i) x (w.J i x u) r + w.Φ i x (fderiv ℝ (w.J i) x r u) =
      Complex.I • fderiv ℝ (w.Φ i) x u r := by
  obtain ⟨C,_⟩ := h.1.coordinates 0 (mem_univ _) i x hx
  obtain ⟨_,dj,dp⟩ := h.1.smooth 0 (mem_univ _) i x hx
  have ha := C.toAdapted 0
  constructor
  · have he := ha.2.2.2.2.self_of_nhds
    have h₁ := (he (w.J i x u)).2
    rw [(he u).1,map_smul,← (he u).2] at h₁
    exact h₁
  · have hj := dj.differentiableAt (by simp)
    have hp := dp.differentiableAt (by simp)
    have D := hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Fin 0 → ℂ) x
    have h₁ : HasFDerivAt (w.J i)
        ((fderiv ℝ (fun q : (Fin 0 → ℂ) × E => w.J i q.2) (0,x)).comp
          (ContinuousLinearMap.inr ℝ (Fin 0 → ℂ) E)) x := hj.hasFDerivAt.comp x D
    have h₂ : HasFDerivAt (w.Φ i)
        ((fderiv ℝ (fun q : (Fin 0 → ℂ) × E => w.Φ i q.2) (0,x)).comp
          (ContinuousLinearMap.inr ℝ (Fin 0 → ℂ) E)) x := hp.hasFDerivAt.comp x D
    rw [h₁.fderiv,h₂.fderiv]
    exact fiber_derivative ha hj hp u r

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
end
