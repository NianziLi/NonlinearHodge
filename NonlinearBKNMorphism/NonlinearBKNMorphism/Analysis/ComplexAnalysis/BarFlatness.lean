import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarFrames

/-!
# Necessity of the matrix integrability condition

Given a smooth pointwise invertible frame, the coefficients are
recovered from its Dolbeault derivative. Their smoothness, complex
antilinearity and flatness follow without a separate regularity
assumption on the coefficients.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E}

variable [NormedSpace ℂ E]
    {A : E → E → Square n} {U : E → Square n}

/-- An invertible solution on an open set. -/
structure FrameOn (A : E → E → Square n) (U : E → Square n) (S : Set E) : Prop where
  isOpen : IsOpen S
  smooth : ContDiffOn ℝ ∞ U S
  unit : ∀ y ∈ S, IsUnit (U y)
  equation : ∀ y ∈ S, ∀ v : E, barD U y v = A y v * U y

variable {S : Set E}

theorem FrameOn.solves (h : FrameOn A U S) (hx : x ∈ S) :
    SolvesAt A U univ x :=
  ⟨h.smooth.contDiffAt (h.isOpen.mem_nhds hx),h.unit _ hx,fun v _ => h.equation _ hx v⟩

theorem FrameOn.near (h : FrameOn A U S) (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, SolvesAt A U univ y :=
  (h.isOpen.eventually_mem hx).mono fun _ hy => h.solves hy

theorem SolvesAt.coefficient (h : SolvesAt A U univ x) (v : E) :
    A x v = barD U x v * (U x)⁻¹ := by
  rw [h.equation v (mem_univ _),
    Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit)]

theorem smooth_of_solution (h : ∀ᶠ y in 𝓝 x, SolvesAt A U univ y) (v : E) :
    ContDiffAt ℝ ∞ (fun y => A y v) x := by
  have hu := h.self_of_nhds
  exact (matrix_mul_smooth (contDiffAt_barD hu.smooth v)
    (matrix_inv_smooth hu.smooth hu.unit)).congr_of_eventuallyEq
      (h.mono fun _ hy => hy.coefficient v)

variable [IsScalarTower ℝ ℂ E]

private theorem second_derivative_frame (h : ∀ᶠ y in 𝓝 x, SolvesAt A U univ y) (u v : E) :
    barD (fun y => barD U y v) x u =
      barD (fun y => A y v) x u * U x + A x v * (A x u * U x) := by
  have he : (fun y => barD U y v) =ᶠ[𝓝 x] fun y => A y v * U y :=
    h.mono fun _ hy => hy.equation v (mem_univ _)
  have hu := h.self_of_nhds
  rw [barD_congr he u,
    barD_matrix_mul ((smooth_of_solution h v).differentiableAt (by simp))
      (hu.smooth.differentiableAt (by simp)), hu.equation u (mem_univ _)]

theorem flat_of_solution (h : ∀ᶠ y in 𝓝 x, SolvesAt A U univ y) : FlatAt A x where
  smooth := smooth_of_solution h
  add u v := by
    have hu := h.self_of_nhds
    rw [hu.coefficient (u+v),hu.coefficient u,hu.coefficient v,barD_add_dir,add_mul]
  smul c v := by
    have hu := h.self_of_nhds
    rw [hu.coefficient (c • v),hu.coefficient v,barD_smul_dir,Matrix.smul_mul]
  flat u v := by
    have hu := h.self_of_nhds
    have hs := barD_comm (hu.smooth.of_le (by simp)) u v
    rw [second_derivative_frame h u v,second_derivative_frame h v u] at hs
    apply hu.unit.mul_left_inj.mp
    rw [sub_mul,sub_mul,mul_assoc,mul_assoc]
    exact sub_eq_sub_iff_add_eq_add.mpr (hs.trans (add_comm _ _))

theorem FrameOn.flat (h : FrameOn A U S) (hx : x ∈ S) : FlatAt A x :=
  flat_of_solution (h.near hx)

theorem OneVariableSolution.frame_iff [FiniteDimensional ℂ E]
    (solve : OneVariableSolution E (Square n)) :
    (∀ᶠ y in 𝓝 x, FlatAt A y) ↔
      ∃ (U : E → Square n) (V : Set E), U x = 1 ∧ x ∈ V ∧ FrameOn A U V := by
  constructor
  · intro h
    obtain ⟨U,V,he,ho,hx,hs,hu,ha⟩ := solve.open_solution h
    exact ⟨U,V,he,hx,ho,hs,hu,ha⟩
  · rintro ⟨U,V,_,hx,h⟩
    exact (h.isOpen.eventually_mem hx).mono fun _ hy => h.flat hy

end NonlinearBKNMorphism.Dolbeault
