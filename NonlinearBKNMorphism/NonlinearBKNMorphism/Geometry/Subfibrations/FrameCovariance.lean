import NonlinearBKNMorphism.Geometry.Subfibrations.RealDolbeaultFrame

/-!
A vertical variation of a map gives a convenient proof of coordinate
independence. The two Wirtinger derivatives commute. The derivative of
the varying coordinate matrix in the fiber direction multiplies a
defect which is zero at the central map.
-/

noncomputable section

open Filter
open scoped ContDiff Topology
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearBKNMorphism.Linearization

namespace NonlinearBKNMorphism.Subfibrations.Variation

universe u
variable {A G H : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H] [IsScalarTower ℝ ℂ H]

variable {x : A} {z : G} {K : A × G → H}

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ G] [IsScalarTower ℝ ℂ H] in
theorem along_source (hK : DifferentiableAt ℝ K (x,z)) (k : Bool) (w : A) :
    delta k (fun t => K (t,z)) x w = delta k K (x,z) (w,0) := by
  have he := hK.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const z x))
  have h (v : A) : fderiv ℝ (fun t => K (t,z)) x v = fderiv ℝ K (x,z) (v,0) :=
    DFunLike.congr_fun he.fderiv v
  unfold delta
  rw [h,h,Prod.smul_mk,smul_zero]

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ G] [IsScalarTower ℝ ℂ H] in
theorem along_fiber (hK : DifferentiableAt ℝ K (x,z)) (k : Bool) (v : G) :
    delta k (fun a => K (x,a)) z v = delta k K (x,z) (0,v) := by
  have he := hK.hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) x z).prodMk (hasFDerivAt_id z))
  have h (a : G) : fderiv ℝ (fun b => K (x,b)) z a = fderiv ℝ K (x,z) (0,a) :=
    DFunLike.congr_fun he.fderiv a
  unfold delta
  rw [h,h,Prod.smul_mk,smul_zero]

omit [IsScalarTower ℝ ℂ A] in
private theorem smooth_delta {f : A → H} (hf : ContDiffAt ℝ 2 f x) (k : Bool) (v : A) :
    DifferentiableAt ℝ (fun y => delta k f y v) x := by
  let S := (if k then (2 : ℂ)⁻¹ •
      (ContinuousLinearMap.fst ℂ H H - Complex.I • ContinuousLinearMap.snd ℂ H H)
    else (2 : ℂ)⁻¹ •
      (ContinuousLinearMap.fst ℂ H H + Complex.I • ContinuousLinearMap.snd ℂ H H)).restrictScalars ℝ
  have d := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h := S.differentiableAt.comp x
    ((d.clm_apply (differentiableAt_const v)).prodMk
      (d.clm_apply (differentiableAt_const (Complex.I • v))))
  cases k <;> exact h

omit [IsScalarTower ℝ ℂ A] in
theorem moving_delta {x : A} {L : A → G →L[ℝ] H} {a : A → G}
    (hL : DifferentiableAt ℝ L x) (ha : DifferentiableAt ℝ a x)
    (hI : ∀ v, L x (Complex.I • v) = Complex.I • L x v) (k : Bool) (w : A) :
    delta k (fun y => L y (a y)) x w =
      L x (delta k a x w) + delta k (fun y => L y (a x)) x w := by
  let K : G →ₗ[ℂ] H := {
    toFun := L x
    map_add' := map_add (L x)
    map_smul' := by
      intro z v
      change L x (z • v) = z • L x v
      rw [complex_smul_split z v,map_add,map_smul,map_smul,hI,complex_smul_split z] }
  have h₁ := hL.hasFDerivAt.clm_apply ha.hasFDerivAt
  have h₂ := hL.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (a x) x)
  have h (v : A) : fderiv ℝ (fun y => L y (a y)) x v =
      L x (fderiv ℝ a x v) + fderiv ℝ (fun y => L y (a x)) x v := by
    rw [h₁.fderiv,h₂.fderiv]
    simp
  unfold delta
  rw [h,h,splitC_add]
  exact congrArg (· + _) (splitC_map K k _ _)


/-- The fiber Jacobian of the changed coordinates at the central map. -/
def matrix (K : A × G → H) (y : A) (z : G) : G →L[ℝ] H :=
  (fderiv ℝ K (y,z)).comp (ContinuousLinearMap.inr ℝ A G)

omit [NormedSpace ℂ A] [NormedSpace ℂ G] [NormedSpace ℂ H]
    [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ G] [IsScalarTower ℝ ℂ H] in
theorem matrix_smooth (hK : ContDiffAt ℝ 2 K (x,z)) :
    DifferentiableAt ℝ (fun q : A × G => matrix K q.1 q.2) (x,z) :=
  ((hK.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).clm_comp
    (differentiableAt_const _)

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ G] in
theorem mixed (hK : ContDiffAt ℝ 2 K (x,z))
    (hI : ∀ᶠ y in 𝓝 x, ∀ b, matrix K y z (Complex.I • b) = Complex.I • matrix K y z b)
    (w : A) (v : G) :
    delta false (fun t => matrix K t z v) x w =
      delta true (fun a => delta false K (x,a) (w,0)) z v := by
  have h : (fun t => matrix K t z v) =ᶠ[𝓝 x] fun t => delta true K (t,z) (0,v) := by
    filter_upwards [hI] with y hy
    symm
    apply vertical_differential
    rw [Prod.smul_mk,smul_zero]
    exact hy v
  have h₁ := along_source (smooth_delta hK true (0,v)) false w
  have h₂ := along_fiber (smooth_delta hK false (w,0)) true v
  rw [h₂,delta_commute hK,← h₁]
  unfold delta at h ⊢
  rw [h.fderiv_eq]


omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ G] [IsScalarTower ℝ ℂ H] [NormedSpace ℂ A] in
private theorem chain {Δ : H → H} (hK : DifferentiableAt ℝ K (x,z))
    (hI : ∀ b, matrix K x z (Complex.I • b) = Complex.I • matrix K x z b)
    (hΔ : DifferentiableAt ℝ Δ (K (x,z))) (v : G) :
    delta true (fun a => Δ (K (x,a))) z v =
      delta true Δ (K (x,z)) (matrix K x z v) := by
  have hk := hK.hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) x z).prodMk (hasFDerivAt_id z))
  have hd := hΔ.hasFDerivAt.comp z hk
  have h (a : G) : fderiv ℝ (fun b => Δ (K (x,b))) z a =
      fderiv ℝ Δ (K (x,z)) (matrix K x z a) := DFunLike.congr_fun hd.fderiv a
  unfold delta
  rw [h,h,hI]

omit [IsScalarTower ℝ ℂ A] in
/-- Differentiate the transformation rule for the nonlinear defect at
a pseudo-holomorphic map. The coefficient functions may be non-holomorphic
in the fiber. -/
theorem covariance {γ : G → G} {Δ : H → H} {Z : A → G} {w : A}
    (hK : ContDiffAt ℝ 2 K (x,z))
    (hI : ∀ᶠ y in 𝓝 x, ∀ b, matrix K y z (Complex.I • b) = Complex.I • matrix K y z b)
    (hγ : DifferentiableAt ℝ γ z)
    (hΔ : DifferentiableAt ℝ Δ (K (x,z)))
    (he : ∀ᶠ b in 𝓝 z, Δ (K (x,b)) = delta false K (x,b) (w,0) +
      matrix K x b (γ b - γ z)) (hZ : DifferentiableAt ℝ Z x) :
    delta false (fun t => matrix K t z (Z t)) x w -
      delta true Δ (K (x,z)) (matrix K x z (Z x)) =
      matrix K x z (delta false Z x w - delta true γ z (Z x)) := by
  have d₁ : DifferentiableAt ℝ (fun y => (y,z)) x :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have d₂ : DifferentiableAt ℝ (fun b => (x,b)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hM : DifferentiableAt ℝ (fun t => matrix K t z) x := by
    have h := (matrix_smooth hK).comp x d₁
    exact h
  have hN : DifferentiableAt ℝ (matrix K x) z := by
    have h := (matrix_smooth hK).comp z d₂
    exact h
  let P := fun b => delta false K (x,b) (w,0)
  have hP : DifferentiableAt ℝ P z := by
    have h := (smooth_delta hK false (w,0)).comp z d₂
    exact h
  have hd (a : G) : fderiv ℝ (fun b => Δ (K (x,b))) z a =
      fderiv ℝ P z a + matrix K x z (fderiv ℝ γ z a) := by
    have hh := (hP.hasFDerivAt.add (hN.hasFDerivAt.clm_apply
      (hγ.hasFDerivAt.sub (hasFDerivAt_const (γ z) z)))).congr_of_eventuallyEq he
    rw [hh.fderiv]
    simp
  have hh : delta true (fun b => Δ (K (x,b))) z (Z x) =
      delta true P z (Z x) + matrix K x z (delta true γ z (Z x)) := by
    let L := matrix K x z
    let T : G →ₗ[ℂ] H := {
      toFun := L
      map_add' := map_add L
      map_smul' := by
        intro c v
        change L (c • v) = c • L v
        have h : L (Complex.I • v) = Complex.I • L v := hI.self_of_nhds v
        rw [complex_smul_split c v,map_add,map_smul,map_smul,h,complex_smul_split c] }
    unfold delta
    rw [hd,hd,splitC_add]
    exact congrArg (_ + ·) (splitC_map T true _ _)
  rw [chain (hK.differentiableAt two_ne_zero) hI.self_of_nhds hΔ] at hh
  rw [moving_delta hM hZ hI.self_of_nhds,mixed hK hI,hh,map_sub]
  unfold P
  abel

end NonlinearBKNMorphism.Subfibrations.Variation
