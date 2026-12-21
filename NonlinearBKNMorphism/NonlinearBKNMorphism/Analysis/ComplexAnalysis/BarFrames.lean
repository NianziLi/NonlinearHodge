import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarSlice

/-!
# Local frames by induction on a complex basis

A partial frame cancels the transformed coefficients in its solved
directions. Solve the next equation for the transformed coefficients,
preserving the old directions, and multiply the frames. A final constant
right multiplication fixes the value at the center.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {A : E → E → Square n} {U : E → Square n}

variable {S : Set E}

omit [IsScalarTower ℝ ℂ E] in
theorem SolvesAt.restrict (h : SolvesAt A U S x) {T : Set E} (ht : T ⊆ S) :
    SolvesAt A U T x :=
  ⟨h.smooth,h.unit,fun v hv => h.equation v (ht hv)⟩

theorem SolvesAt.transport {V : E → Square n} (hs : ContDiffAt ℝ ∞ U x)
    (hu : IsUnit (U x)) (hv : SolvesAt (gauge A U) V S x) :
    SolvesAt A (fun y => U y * V y) S x := by
  refine ⟨matrix_mul_smooth hs hv.smooth,hu.mul hv.unit,?_⟩
  intro v h
  rw [barD_matrix_mul (hs.differentiableAt (by simp)) (hv.smooth.differentiableAt (by simp)),
    hv.equation v h, ← mul_assoc, gauge_eq A hu, sub_mul, ← mul_assoc]
  abel

theorem SolvesAt.right (h : SolvesAt A U S x) {C : Square n} (hc : IsUnit C) :
    SolvesAt A (fun y => U y * C) S x := by
  refine ⟨matrix_mul_smooth h.smooth contDiffAt_const,h.unit.mul hc,?_⟩
  intro v hv
  rw [barD_matrix_mul (h.smooth.differentiableAt (by simp))
    (differentiableAt_const C),barD_const,mul_zero,add_zero,h.equation v hv,mul_assoc]

theorem SolvesAt.span (h : SolvesAt A U S x) (ha : FlatAt A x) :
    SolvesAt A U (Submodule.span ℂ S : Set E) x := by
  refine ⟨h.smooth,h.unit,?_⟩
  intro v hv
  change v ∈ Submodule.span ℂ S at hv
  induction hv using Submodule.span_induction with
  | mem w hw => exact h.equation w hw
  | zero =>
    have hz : A x 0 = 0 := by simpa using ha.smul 0 0
    simp [barD,hz]
  | add a b _ _ h₁ h₂ =>
    rw [barD_add_dir,ha.add,h₁,h₂,add_mul]
  | smul c w _ hw =>
    rw [barD_smul_dir,ha.smul,hw,Matrix.smul_mul]

theorem OneVariableSolution.insert (solve : OneVariableSolution E (Square n))
    (h : ∀ᶠ y in 𝓝 x, FlatAt A y) (hu : ∀ᶠ y in 𝓝 x, SolvesAt A U S y)
    (v : E) (l : E →L[ℂ] ℂ) (hl : l v = 1) (hs : ∀ w ∈ S, l w = 0) :
    ∃ V : E → Square n, ∀ᶠ y in 𝓝 x, SolvesAt A V (insert v S) y := by
  have hf : ∀ᶠ y in 𝓝 x, FlatAt (gauge A U) y := by
    filter_upwards [h,hu] with y hy hy'
    exact hy.gauge_flat hy'.smooth hy'.unit
  have hz : ∀ᶠ y in 𝓝 x, ∀ w ∈ S, gauge A U y w = 0 := by
    filter_upwards [hu] with y hy
    exact fun w hw => (gauge_eq_zero_iff A hy.unit w).mpr (hy.equation w hw)
  obtain ⟨V,hV⟩ := solve.insert_zero hf v l hl S hs hz
  refine ⟨fun y => U y * V y,?_⟩
  filter_upwards [hu,hV] with y hy hy'
  exact hy'.transport hy.smooth hy.unit

variable [FiniteDimensional ℂ E]

theorem OneVariableSolution.on_basis (solve : OneVariableSolution E (Square n))
    (h : ∀ᶠ y in 𝓝 x, FlatAt A y) {ι : Type*} (e : Module.Basis ι ℂ E)
    (I : Finset ι) :
    ∃ U : E → Square n, ∀ᶠ y in 𝓝 x, SolvesAt A U (e '' (I : Set ι)) y := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,Eventually.of_forall fun y => ⟨contDiffAt_const,isUnit_one,?_⟩⟩
    simp
  | @insert i I hi ih =>
    obtain ⟨U,hU⟩ := ih
    let l := (e.coord i).toContinuousLinearMap
    have hl : l (e i) = 1 := by
      change e.repr (e i) i = 1
      simp
    have hs : ∀ w ∈ e '' (I : Set ι), l w = 0 := by
      rintro _ ⟨j,hj,rfl⟩
      have hj' : j ≠ i := by rintro rfl; exact hi hj
      change e.repr (e j) i = 0
      simp [hj']
    rw [Finset.coe_insert,Set.image_insert_eq]
    exact solve.insert h hU (e i) l hl hs

theorem OneVariableSolution.local_solution (solve : OneVariableSolution E (Square n))
    (h : ∀ᶠ y in 𝓝 x, FlatAt A y) :
    ∃ U : E → Square n, U x = 1 ∧ ∀ᶠ y in 𝓝 x, SolvesAt A U univ y := by
  let e := Module.finBasis ℂ E
  obtain ⟨U,hU⟩ := solve.on_basis h e Finset.univ
  have hi := hU.self_of_nhds.unit
  refine ⟨fun y => U y * (U x)⁻¹,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hi),?_⟩
  filter_upwards [h,hU] with y hy hy'
  have hsol := hy'.span hy
  rw [Finset.coe_univ,Set.image_univ,e.span_eq,Submodule.top_coe] at hsol
  exact hsol.right (Matrix.isUnit_nonsing_inv_iff.mpr hi)

theorem OneVariableSolution.open_solution (solve : OneVariableSolution E (Square n))
    (h : ∀ᶠ y in 𝓝 x, FlatAt A y) :
    ∃ (U : E → Square n) (V : Set E), U x = 1 ∧ IsOpen V ∧ x ∈ V ∧
      ContDiffOn ℝ ∞ U V ∧ (∀ y ∈ V, IsUnit (U y)) ∧
      ∀ y ∈ V, ∀ v : E, barD U y v = A y v * U y := by
  obtain ⟨U,hx,hU⟩ := solve.local_solution h
  obtain ⟨V,hV,ho,hy⟩ := mem_nhds_iff.mp hU
  exact ⟨U,V,hx,ho,hy,fun _ hz => (hV hz).smooth.contDiffWithinAt,
    fun _ hz => (hV hz).unit,fun _ hz v => (hV hz).equation v (mem_univ _)⟩

end NonlinearBKNMorphism.Dolbeault
