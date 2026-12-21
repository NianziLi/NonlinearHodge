import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKRealCoordinates

noncomputable section
open Filter
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

/-- In a metric-orthogonal basis the diagonal entries of the square are
the squared lengths of the images divided by those of the basis vectors. -/
private theorem squareTrace {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (g : LinearMap.BilinForm ℝ V)
    (gs : ∀ v w, g v w = g w v) (gp : ∀ v, v ≠ 0 → 0 < g v v)
    (C : V →ₗ[ℝ] V) (hC : ∀ v w, g (C v) w = g (C w) v) :
    0 ≤ LinearMap.trace ℝ V (C.comp C) ∧
      (LinearMap.trace ℝ V (C.comp C) = 0 → C = 0) := by
  classical
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := g) ⟨gs⟩
  have projection (i) (v : V) : g (b i) v = b.repr v i * g (b i) (b i) := by
    calc
      _ = g (b i) (∑ j, b.repr v j • b j) := by rw [b.sum_repr]
      _ = ∑ j, b.repr v j * g (b i) (b j) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := by
        refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
        intro j _ hji
        rw [show g (b i) (b j) = 0 from hb hji.symm, mul_zero]
  let d := fun i => b.repr (C (C (b i))) i
  have diag (i) : d i * g (b i) (b i) = g (C (b i)) (C (b i)) := by
    unfold d
    rw [← projection, gs, hC]
  have dn (i) : 0 ≤ d i := by
    apply nonneg_of_mul_nonneg_left _ (gp _ (b.ne_zero i))
    rw [diag]
    by_cases he : C (b i) = 0
    · simp [he]
    exact (gp _ he).le
  have tr : LinearMap.trace ℝ V (C.comp C) = ∑ i, d i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, d]
  rw [tr]
  refine ⟨Finset.sum_nonneg (fun i _ => dn i), fun he => b.ext ?_⟩
  intro i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => dn j)).mp he i (Finset.mem_univ _)
  have h := diag i
  rw [hz, zero_mul] at h
  change C (b i) = 0
  by_contra hne
  exact (ne_of_gt (gp _ hne)) h.symm

private theorem rTrace_linear (B : EndR n) :
    rTrace B = LinearMap.trace ℝ (Coord n) B.toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (realFrame n), Matrix.trace]
  simp only [rTrace, Module.Basis.coord_apply, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]

/-- The complex-linear part of B makes no contribution to the trace pairing. -/
theorem antiTrace_square (B : EndR n) :
    rTrace ((antiPart B).comp B) = rTrace ((antiPart B).comp (antiPart B)) := by
  let C := antiPart B
  have hj (v : Coord n) : J n (C (J n v)) = C v := by
    simp only [C, antiPart_apply, J_sq, map_neg, map_smul, map_add, neg_neg]
    rw [add_comm]
  have he : (J n).comp (C.comp ((J n).comp B)) = C.comp B := by
    apply ContinuousLinearMap.ext
    intro v
    exact hj (B v)
  have hc : rTrace (C.comp (((J n).comp B).comp (J n))) = rTrace (C.comp B) := by
    calc
      _ = rTrace ((J n).comp (C.comp ((J n).comp B))) := by
        rw [rTrace_linear,rTrace_linear]
        exact LinearMap.trace_comp_comm' (J n).toLinearMap (C.comp ((J n).comp B)).toLinearMap
      _ = _ := by rw [he]
  change rTrace (C.comp B) = rTrace (C.comp ((2:ℝ)⁻¹ • (B + ((J n).comp B).comp (J n))))
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_add]
  have ha (A D : EndR n) : rTrace ((2:ℝ)⁻¹ • (A + D)) =
      (2:ℝ)⁻¹ * (rTrace A + rTrace D) := by
    simp only [rTrace, add_apply, smul_apply, map_smul,
      map_add, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [ha,hc]
  ring

private theorem metricSymm {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) (v w : Coord n) :
    om c x v (Complex.I • w) = om c x w (Complex.I • v) := by
  obtain ⟨ha,hj,_,_⟩ := (ho.1 c).2.2 x hx
  have h := ha (v + Complex.I • w)
  have hj' := hj w (Complex.I • v)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at hj'
  simp only [map_add, add_apply, ha] at h
  linarith

/-- The self-adjoint anti-linear part has nonnegative trace pairing with
the original jet, with equality precisely when that part vanishes. -/
theorem antiTrace_criterion {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) (B : EndR n)
    (hs : ∀ v w, om c x (antiPart B v) (Complex.I • w) =
      om c x (antiPart B w) (Complex.I • v)) :
    0 ≤ rTrace ((antiPart B).comp B) ∧ (rTrace ((antiPart B).comp B) = 0 ↔ antiPart B = 0) := by
  let g : LinearMap.BilinForm ℝ (Coord n) :=
    (ContinuousLinearMap.toLinearMap₁₂ (om c x)).compl₂ (J n).toLinearMap
  have sq := squareTrace g (metricSymm ho c hx) ((ho.1 c).2.2 x hx).2.2.1
    (antiPart B).toLinearMap hs
  rw [antiTrace_square,rTrace_linear]
  refine ⟨sq.1, fun hz => ?_, fun hz => ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun (sq.2 hz) v
  · rw [hz]
    exact map_zero (LinearMap.trace ℝ (Coord n))

theorem antiTrace_nonneg {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) (B : EndR n)
    (hs : ∀ v w, om c x (antiPart B v) (Complex.I • w) =
      om c x (antiPart B w) (Complex.I • v)) :
    0 ≤ rTrace ((antiPart B).comp B) ∧
      (rTrace ((antiPart B).comp B) = 0 → ∀ v, B (Complex.I • v) = Complex.I • B v) := by
  obtain ⟨hn,hz⟩ := antiTrace_criterion ho c hx B hs
  refine ⟨hn, fun he v => ?_⟩
  have h : antiPart B (J n v) = 0 := by rw [hz.mp he]; rfl
  rw [antiPart_apply,J_sq,map_neg,map_neg,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))

private theorem evalDerivative {A : Coord n → Bilinear n} {x : Coord n}
    (ha : DifferentiableAt ℝ A x) {W : Coord n → Coord n} (hw : DifferentiableAt ℝ W x)
    (v w : Coord n) :
    fderiv ℝ (fun z => A z (W z) w) x v =
      A x (fderiv ℝ W x v) w + fderiv ℝ A x v (W x) w := by
  have hd := (ha.hasFDerivAt.clm_apply hw.hasFDerivAt).clm_apply
    (hasFDerivAt_const w x (𝕜 := ℝ))
  rw [hd.fderiv]
  simp

private theorem constDerivative {A : Coord n → Bilinear n} {x : Coord n}
    (ha : DifferentiableAt ℝ A x) (u v w : Coord n) :
    fderiv ℝ (fun z => A z v w) x u = fderiv ℝ A x u v w := by
  simpa using evalDerivative ha (W := fun _ => v) (differentiableAt_const v) u w

private theorem derivativeSkew {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) (u v w : Coord n) :
    fderiv ℝ (om c) x u v w = -fderiv ℝ (om c) x u w v := by
  have ha := ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
  have hd (a : Coord n) : fderiv ℝ (om c) x u a a = 0 := by
    have he : (fun z => om c z a a) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [c.openDom.mem_nhds hx] with z hz
      exact ((ho.1 c).2.2 z hz).1 a
    rw [← constDerivative ha, he.fderiv_eq]
    simp
  have h := hd (v+w)
  simp only [map_add, add_apply, hd] at h
  linarith

/-- The anti-linear component of the derivative of a metric gradient
is self-adjoint. The derivatives of the metric cancel by closedness. -/
theorem antiPart_symm_gradient {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) (W : Coord n → Coord n) (u : Coord n → ℝ)
    (hW : ContDiffAt ℝ ∞ W x) (hu : ContDiffAt ℝ ∞ u x)
    (hgrad : ∀ᶠ z in 𝓝 x, ∀ v, om c z (W z) (Complex.I • v) = fderiv ℝ u z v) :
    ∀ v w, om c x (antiPart (fderiv ℝ W x) v) (Complex.I • w) =
      om c x (antiPart (fderiv ℝ W x) w) (Complex.I • v) := by
  have ha := ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
  have hw := hW.differentiableAt (by simp)
  have hu' : ContDiffAt ℝ ∞ (fderiv ℝ u) x := hu.fderiv_right (by simp)
  have hh (v w : Coord n) :
      om c x (fderiv ℝ W x v) (Complex.I • w) + fderiv ℝ (om c) x v (W x) (Complex.I • w) =
      fderiv ℝ (fderiv ℝ u) x v w := by
    have he : (fun z => om c z (W z) (Complex.I • w)) =ᶠ[𝓝 x] (fun z => fderiv ℝ u z w) :=
      hgrad.mono fun _ h => h w
    have hd := (hu'.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const w x (𝕜 := ℝ))
    rw [← evalDerivative ha hw, he.fderiv_eq, hd.fderiv]
    simp
  have hs (v w : Coord n) :
      fderiv ℝ (om c) x (W x) v (Complex.I • w) =
      fderiv ℝ (om c) x (W x) w (Complex.I • v) := by
    have he : (fun z => om c z v (Complex.I • w)) =ᶠ[𝓝 x]
        (fun z => om c z w (Complex.I • v)) := by
      filter_upwards [c.openDom.mem_nhds hx] with z hz
      exact metricSymm ho c hz v w
    rw [← constDerivative ha, ← constDerivative ha, he.fderiv_eq]
  obtain ⟨_,hj,_,hcl⟩ := (ho.1 c).2.2 x hx
  have hc (v w : Coord n) :
      fderiv ℝ (om c) x (W x) v (Complex.I • w) -
        fderiv ℝ (om c) x v (W x) (Complex.I • w) +
        fderiv ℝ (om c) x (Complex.I • w) (W x) v = 0 := by
    have h := hcl (W x) v (Complex.I • w)
    rw [derivativeSkew ho c hx v (Complex.I • w) (W x), ← sub_eq_add_neg] at h
    exact h
  have hess := hu.isSymmSndFDerivAt (by simp)
  intro v w
  have hz := hh (Complex.I • v) (Complex.I • w)
  have hy := hh (Complex.I • w) (Complex.I • v)
  simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at hz hy
  simp only [antiPart_apply,J_apply,map_smul,map_add,smul_apply,add_apply,smul_eq_mul,hj]
  linarith only [hz,hy,hh v w,hh w v,hc v w,hc w v,hs v w,
    hess.eq v w,hess.eq (Complex.I • v) (Complex.I • w)]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
