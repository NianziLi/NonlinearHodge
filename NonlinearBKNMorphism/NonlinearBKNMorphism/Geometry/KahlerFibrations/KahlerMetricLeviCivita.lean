import NonlinearBKNMorphism.Geometry.KahlerFibrations.KahlerParallelFields

/-! # The Levi-Civita coefficients of a closed Hermitian metric -/

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.KahlerParallel

open RelativeSymplectic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

private def koszulTensor (T : V →L[ℝ] Form V) : V →L[ℝ] Form V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => T a + T.flip a - (T.flip a).flip
      map_add' := by
        intro a b
        ext u v
        simp only [map_add, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
        ring
      map_smul' := by
        intro c a
        ext u v
        simp [mul_add, mul_sub] }

private def metricDual (m : Form V) (positive : ∀ v : V, v ≠ 0 → 0 < m v v) :
    V ≃L[ℝ] (V →L[ℝ] ℝ) :=
  let j := ContinuousLinearMap.snd ℝ V V
  fiberEquiv (m.bilinearComp j j) (by
    intro v null
    by_contra ne
    exact (ne_of_gt (positive v ne)) (null v))

private def koszulCoefficients (m : Form V)
    (positive : ∀ v : V, v ≠ 0 → 0 < m v v) (T : V →L[ℝ] Form V) : V →L[ℝ] V →L[ℝ] V :=
  let post := ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) V
    (metricDual m positive).symm.toContinuousLinearMap
  post.comp ((1 / 2 : ℝ) • koszulTensor T)

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem pair_koszulCoefficients (m : Form V)
    (positive : ∀ v : V, v ≠ 0 → 0 < m v v) (T : V →L[ℝ] Form V) (a u v : V) :
    2 * m (koszulCoefficients m positive T a u) v = T a u v + T u a v - T v a u := by
  let l := ((1 / 2 : ℝ) • koszulTensor T) a u
  have e : m (koszulCoefficients m positive T a u) v = l v :=
    congrArg (fun k : V →L[ℝ] ℝ => k v) ((metricDual m positive).apply_symm_apply l)
  rw [e]
  simp [l, koszulTensor]

/-- The Kähler form in complex coordinates, with the complex structure
inserted in the first argument. -/
def kahlerForm (g : V → Form V) (p : V) : Form V :=
  (g p).comp complexStructure

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
/-- Evaluation on fixed tangent vectors commutes with the Fréchet derivative. -/
theorem fderiv_metric_eval {g : V → Form V} {p : V} (hg : DifferentiableAt ℝ g p)
    (a u v : V) : fderiv ℝ (fun z => g z u v) p a = fderiv ℝ g p a u v := by
  let L := (ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) u)
  have h : HasFDerivAt g (fderiv ℝ g p) p :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := g) (x := p) hg
  exact congrArg (fun A : V →L[ℝ] ℝ => A a)
    (L.hasFDerivAt.comp (𝕜 := ℝ) (f := g) p h).fderiv

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 500000 in
omit [FiniteDimensional ℝ V] in
private theorem fderiv_kahlerForm {g : V → Form V} {p : V} (hg : DifferentiableAt ℝ g p)
    (a u v : V) : fderiv ℝ (kahlerForm g) p a u v = fderiv ℝ g p a (Complex.I • u) v := by
  let L := (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ)).flip
    (complexStructure (V := V))
  have h : HasFDerivAt g (fderiv ℝ g p) p :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := g) (x := p) hg
  have d : HasFDerivAt (kahlerForm g) (L.comp (fderiv ℝ g p)) p :=
    HasFDerivAt.comp (𝕜 := ℝ) (f := g) (g := L) p L.hasFDerivAt h
  exact congrArg (fun A : V →L[ℝ] Form V => A a u v)
    (HasFDerivAt.fderiv (𝕜 := ℝ) (f := kahlerForm g) (x := p) d)

/-- From a differentiable Hermitian metric with closed Kähler form,
construct the fiber Levi-Civita coefficients by the Koszul formula and
prove that they preserve the complex structure. -/
def KahlerMetricAt.ofClosed {g : V → Form V} {p : V} (hg : DifferentiableAt ℝ g p)
    (symm : ∀ᶠ z in 𝓝 p, ∀ u v, g z u v = g z v u)
    (herm : ∀ᶠ z in 𝓝 p, ∀ u v, g z (Complex.I • u) (Complex.I • v) = g z u v)
    (positive : ∀ v : V, v ≠ 0 → 0 < g p v v)
    (closed : ∀ a u v, RelativeSymplectic.exterior (kahlerForm g) p a u v = 0) :
    KahlerMetricAt g p := by
  let T := fderiv ℝ g p
  let Γ := koszulCoefficients (g p) positive T
  have pair := pair_koszulCoefficients (g p) positive T
  have dSymm (a u v : V) : T a u v = T a v u := by
    have h : (fun z => g z u v) =ᶠ[𝓝 p] (fun z => g z v u) := symm.mono (fun _ h => h u v)
    rw [← fderiv_metric_eval hg, ← fderiv_metric_eval hg, h.fderiv_eq]
  have dHerm (a u v : V) : T a (Complex.I • u) (Complex.I • v) = T a u v := by
    have h : (fun z => g z (Complex.I • u) (Complex.I • v)) =ᶠ[𝓝 p] (fun z => g z u v) :=
      herm.mono (fun _ h => h u v)
    rw [← fderiv_metric_eval hg, ← fderiv_metric_eval hg, h.fderiv_eq]
  have skew (u v : V) : g p (Complex.I • u) v = -g p u (Complex.I • v) := by
    have h := herm.self_of_nhds u (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have dSkew (a u v : V) : T a (Complex.I • u) v = -T a u (Complex.I • v) := by
    have h := dHerm a u (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have cyclic (a u v : V) :
      T a (Complex.I • u) v + T u (Complex.I • v) a + T v (Complex.I • a) u = 0 := by
    simpa only [RelativeSymplectic.exterior, fderiv_kahlerForm hg] using closed a u v
  have detect (u w : V) (h : ∀ v, g p u v = g p w v) : u = w := by
    apply sub_eq_zero.mp
    by_cases e : u - w = 0
    · exact e
    · have hz : g p (u - w) (u - w) = 0 := by
        rw [map_sub (g p), ContinuousLinearMap.sub_apply, h, sub_self]
      exact False.elim ((ne_of_gt (positive _ e)) hz)
  refine ⟨Γ, positive, herm.self_of_nhds, ?_, ?_, ?_⟩
  · intro a u
    apply detect
    intro v
    have h₁ := pair a u v
    have h₂ := pair u a v
    rw [dSymm v u a] at h₂
    linarith
  · intro a u v
    have h₁ := pair a u v
    have h₂ := pair a v u
    rw [symm.self_of_nhds (Γ a v) u, dSymm a v u] at h₂
    linarith
  · intro a u
    apply detect
    intro v
    rw [skew]
    have h₁ := pair a (Complex.I • u) v
    have h₂ := pair a u (Complex.I • v)
    have c₁ := cyclic a u v
    have c₂ := cyclic a (Complex.I • u) (Complex.I • v)
    simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
      ContinuousLinearMap.neg_apply, dHerm] at c₂
    rw [dSkew a u v] at h₁
    rw [dSkew a u v, dSkew v a u, dSymm u (Complex.I • v) a] at c₁
    rw [dSymm (Complex.I • u) v a] at c₂
    linarith

end NonlinearHodge.PaperGeometry.KahlerParallel
