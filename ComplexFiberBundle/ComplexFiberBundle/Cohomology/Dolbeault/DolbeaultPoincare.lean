import ComplexFiberBundle.Analysis.ComplexAnalysis.CauchyGreenPrimitive
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # The local Dolbeault–Poincaré lemma in degree one -/

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.LocalDolbeault

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private abbrev Coordinates (ι : Type) := ι → ℂ

/-- One coordinate is separated from the remaining parameters. -/
private def splitCoordinate (j : ι) :
    Coordinates ι ≃L[ℂ] (Coordinates {i : ι // i ≠ j} × ℂ) :=
  (show Coordinates ι ≃ₗ[ℂ] (Coordinates {i : ι // i ≠ j} × ℂ) from
    { toFun := fun x => (fun i => x i, x j)
      invFun := fun p k => if h : k = j then p.2 else p.1 ⟨k,h⟩
      left_inv := by
        intro x
        funext i
        by_cases h : i = j <;> simp [h]
      right_inv := by
        intro p
        apply Prod.ext
        · funext i
          exact dite_eq_right i.property
        · exact dite_eq_left rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

private theorem splitCoordinate_axis_same (j : ι) :
    splitCoordinate j (Pi.single j (1 : ℂ)) = (0,1) := by
  apply Prod.ext
  · funext i
    change (Pi.single j 1 : ι → ℂ) i.val = 0
    simp [i.property]
  · change (Pi.single j 1 : ι → ℂ) j = 1
    simp

private theorem splitCoordinate_axis_other {i j : ι} (hij : i ≠ j) :
    (splitCoordinate j (Pi.single i (1 : ℂ))).2 = 0 := by
  change (Pi.single i 1 : ι → ℂ) j = 0
  simp [hij.symm]

/-- Locally solve the j-th component while preserving all previously
vanishing coordinate derivatives. -/
private theorem solve_coordinate {U : Set (Coordinates ι)} (openU : IsOpen U)
    {x : Coordinates ι} (hx : x ∈ U) {g : Coordinates ι → ℂ}
    (smooth : ContDiffOn ℝ ∞ g U) (j : ι) (S : Finset ι) (hj : j ∉ S)
    (vanishing : ∀ i ∈ S, ∀ y ∈ U, dbar g y (Pi.single i 1) = 0) :
    ∃ V : Set (Coordinates ι), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ u : Coordinates ι → ℂ,
      ContDiff ℝ ∞ u ∧ ∀ y ∈ V, dbar u y (Pi.single j 1) = g y ∧
        ∀ i ∈ S, dbar u y (Pi.single i 1) = 0 := by
  let e := splitCoordinate j
  let W := e.symm ⁻¹' U
  have openW : IsOpen W := openU.preimage e.symm.continuous
  have inW : e x ∈ W := by simpa [W] using hx
  let h := g ∘ e.symm
  have hs : ContDiffOn ℝ ∞ h W :=
    smooth.comp (e.symm.contDiff.restrict_scalars ℝ).contDiffOn (fun _ hy => hy)
  obtain ⟨ρ, hρ, sub, u, hu, solved⟩ := CauchyGreen.local_parameter_primitive openW hs inW
  let V := e ⁻¹' Metric.ball (e x) ρ
  refine ⟨V, Metric.isOpen_ball.preimage e.continuous,
    (show e x ∈ Metric.ball (e x) ρ from Metric.mem_ball_self hρ),
    ?_, u ∘ e, hu.comp (e.contDiff.restrict_scalars ℝ), ?_⟩
  · intro y hy
    have sy : e.symm (e y) ∈ U := sub hy
    simpa only [e.symm_apply_apply] using sy
  · intro y hy
    have derivatives (v : Coordinates ι) : dbar (u ∘ e) y v = dbar u (e y) (e v) := by
      rw [dbar_comp_holomorphic (f := u) (g := e) (hu.differentiable (by simp) _) e.differentiableAt,
        e.fderiv, ContinuousLinearEquiv.coe_coe]
    have last : e (Pi.single j (1 : ℂ)) = (0,1) := splitCoordinate_axis_same j
    have sol := solved (e y) hy
    refine ⟨?_, ?_⟩
    · rw [derivatives, last, sol.1]
      exact congrArg g (e.symm_apply_apply y)
    · intro i hi
      let a := (e (Pi.single i (1 : ℂ))).1
      have other : e (Pi.single i (1 : ℂ)) = (a,0) :=
        Prod.ext rfl (splitCoordinate_axis_other (fun eq => hj (eq ▸ hi)))
      rw [derivatives, other]
      apply sol.2
      intro w hw
      let q := ((e y).1,w)
      have hy' : e.symm q ∈ U := hw
      have dg : DifferentiableAt ℝ g (e.symm q) :=
        (smooth.contDiffAt (openU.mem_nhds hy')).differentiableAt (by simp)
      have d : dbar h q (a,0) = dbar g (e.symm q) (e.symm (a,0)) := by
        change dbar (g ∘ e.symm) q (a,0) = _
        rw [dbar_comp_holomorphic (f := g) (g := e.symm) dg e.symm.differentiableAt,
          e.symm.fderiv, ContinuousLinearEquiv.coe_coe]
      rw [d, ← other, e.symm_apply_apply]
      exact vanishing i hi _ hy'

omit [DecidableEq ι] in
private theorem smooth_dbar_coefficient {u : Coordinates ι → ℂ}
    (smooth : ContDiff ℝ ∞ u) (v : Coordinates ι) :
    ContDiff ℝ ∞ (fun y => dbar u y v) := by
  have hu := (contDiff_infty_iff_fderiv.mp smooth).2
  have A (a : Coordinates ι) : ContDiff ℝ ∞ (fun y => fderiv ℝ u y a) :=
    hu.clm_apply contDiff_const
  simp only [dbar, antiPart_apply, smul_eq_mul]
  exact contDiff_const.mul ((A v).add (contDiff_const.mul (A (Complex.I • v))))

omit [DecidableEq ι] in
private theorem dbar_sub_of_differentiable {f g : Coordinates ι → ℂ}
    {y : Coordinates ι} (df : DifferentiableAt ℝ f y) (dg : DifferentiableAt ℝ g y)
    (v : Coordinates ι) :
    dbar (fun z => f z - g z) y v = dbar f y v - dbar g y v := by
  rw [dbar, fderiv_fun_sub df dg]
  simp only [dbar, antiPart_apply, sub_apply, smul_eq_mul]
  ring

/-- The smooth scalar degree-one Dolbeault–Poincaré lemma in finite
coordinate spaces, expressed in the coordinate basis. -/
theorem local_primitive_of_closed_coefficients {U : Set (Coordinates ι)}
    (openU : IsOpen U) (g : ι → Coordinates ι → ℂ)
    (smooth : ∀ j, ContDiffOn ℝ ∞ (g j) U)
    (closed : ∀ y ∈ U, ∀ i j, dbar (g j) y (Pi.single i 1) = dbar (g i) y (Pi.single j 1))
    {x : Coordinates ι} (hx : x ∈ U) :
    ∃ V : Set (Coordinates ι), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ u : Coordinates ι → ℂ,
      ContDiff ℝ ∞ u ∧ ∀ y ∈ V, ∀ j, dbar u y (Pi.single j 1) = g j y := by
  have solve (S : Finset ι) :
      ∃ V : Set (Coordinates ι), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ u : Coordinates ι → ℂ,
        ContDiff ℝ ∞ u ∧ ∀ y ∈ V, ∀ j ∈ S, dbar u y (Pi.single j 1) = g j y := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨U,openU,hx,Subset.rfl,fun _ => 0,contDiff_const,by simp⟩
    | insert j S hj ih =>
      obtain ⟨V,oV,hxV,VU,u,hu,solved⟩ := ih
      let residual (i : ι) := fun y => g i y - dbar u y (Pi.single i 1)
      have smoothU (i : ι) : ContDiff ℝ ∞ (fun y => dbar u y (Pi.single i 1)) :=
        smooth_dbar_coefficient hu _
      have hs (i : ι) : ContDiffOn ℝ ∞ (residual i) V :=
        ((smooth i).mono VU).sub (smoothU i).contDiffOn
      have residualDeriv (i : ι) (y : Coordinates ι) (hy : y ∈ V) (v : Coordinates ι) :
          dbar (residual i) y v = dbar (g i) y v -
            dbar (fun z => dbar u z (Pi.single i 1)) y v :=
        dbar_sub_of_differentiable
          (((smooth i).contDiffAt (openU.mem_nhds (VU hy))).differentiableAt (by simp))
          ((smoothU i).differentiable (by simp) _) _
      have remainingClosed (y : Coordinates ι) (hy : y ∈ V) (i : ι) :
          dbar (residual j) y (Pi.single i 1) = dbar (residual i) y (Pi.single j 1) := by
        rw [residualDeriv j y hy, residualDeriv i y hy, closed y (VU hy) i j]
        have h2 : ContDiffAt ℝ 2 u y := hu.contDiffAt.of_le (by decide)
        have commutes := dbarOne_dbar h2 (Pi.single i 1) (Pi.single j 1)
        unfold dbarOne at commutes
        rw [sub_eq_zero.mp commutes]
      have hold (i : ι) (hi : i ∈ S) (y : Coordinates ι) (hy : y ∈ V) :
          dbar (residual j) y (Pi.single i 1) = 0 := by
        rw [remainingClosed y hy]
        have eq : residual i =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [oV.mem_nhds hy] with z hz
          exact sub_eq_zero.mpr (solved z hz i hi).symm
        rw [dbar_congr_germ eq]
        simp [dbar, antiPart_apply]
      obtain ⟨W,oW,hxW,WV,w,hw,step⟩ := solve_coordinate oV hxV (hs j) j S hj hold
      refine ⟨W,oW,hxW,WV.trans VU,u+w,hu.add hw,?_⟩
      intro y hy i hi
      have atY := step y hy
      rw [dbar_add (hu.differentiable (by simp) _) (hw.differentiable (by simp) _)]
      rcases Finset.mem_insert.mp hi with rfl | old
      · rw [atY.1]
        dsimp [residual]
        abel
      · rw [atY.2 i old, add_zero]
        exact solved y (WV hy) i old
  obtain ⟨V,oV,hxV,VU,u,hu,sol⟩ := solve Finset.univ
  exact ⟨V,oV,hxV,VU,u,hu,fun y hy j => sol y hy j (Finset.mem_univ _)⟩

section FiniteRank

open TangentForms

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- A smooth closed (0,1)-form with values in a finite-dimensional
complex coefficient space is locally the Dolbeault derivative of a
smooth function. The neighborhood can be chosen for all coefficients. -/
theorem local_primitive_of_closed_form {U : Set E} (openU : IsOpen U)
    (A : E → AntiOne E F)
    (smooth : ∀ v, ContDiffOn ℝ ∞ (fun y => A y v) U)
    (closed : ∀ y ∈ U, ∀ v w, dbarOne (fun z t => A z t) y v w = 0)
    {x : E} (hx : x ∈ U) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ u : E → F,
      ContDiff ℝ ∞ u ∧ ∀ y ∈ V, ∀ v : E, dbar u y v = A y v := by
  classical
  let I := Fin (Module.finrank ℂ E)
  let J := Fin (Module.finrank ℂ F)
  let e : E ≃L[ℂ] Coordinates I := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let f : F ≃L[ℂ] Coordinates J := (Module.finBasis ℂ F).equivFun.toContinuousLinearEquiv
  let eval (j : J) := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) j).comp
    f.toContinuousLinearMap
  let W := e.symm ⁻¹' U
  have oW : IsOpen W := openU.preimage e.symm.continuous
  have hxW : e x ∈ W := by simpa [W] using hx
  let g (j : J) (i : I) (z : Coordinates I) :=
    eval j (A (e.symm z) (e.symm (Pi.single i 1)))
  have smoothG (j : J) (i : I) : ContDiffOn ℝ ∞ (g j i) W :=
    (eval j).contDiff.restrict_scalars ℝ |>.comp_contDiffOn
      ((smooth _).comp (e.symm.contDiff.restrict_scalars ℝ).contDiffOn (fun _ h => h))
  have gDerivative (j : J) (i : I) (z : Coordinates I) (hz : z ∈ W) (v : Coordinates I) :
      dbar (g j i) z v =
        eval j (dbar (fun y => A y (e.symm (Pi.single i 1))) (e.symm z) (e.symm v)) := by
    let ai := fun y => A y (e.symm (Pi.single i 1))
    have hd : DifferentiableAt ℝ ai (e.symm z) :=
      ((smooth _).contDiffAt (openU.mem_nhds hz)).differentiableAt (by simp)
    change dbar (eval j ∘ (ai ∘ e.symm)) z v = _
    rw [dbar_holomorphic_comp (f := ai ∘ e.symm) (g := eval j) (eval j).differentiableAt
      (hd.comp z (e.symm.differentiableAt.restrictScalars ℝ)),
      dbar_comp_holomorphic (f := ai) (g := e.symm) hd e.symm.differentiableAt,
      (eval j).hasFDerivAt.fderiv, e.symm.fderiv, ContinuousLinearEquiv.coe_coe]
  have closedG (j : J) (z : Coordinates I) (hz : z ∈ W) (i k : I) :
      dbar (g j k) z (Pi.single i 1) = dbar (g j i) z (Pi.single k 1) := by
    rw [gDerivative j k z hz, gDerivative j i z hz]
    have ec := closed (e.symm z) hz (e.symm (Pi.single i 1)) (e.symm (Pi.single k 1))
    unfold dbarOne at ec
    rw [sub_eq_zero.mp ec]
  have primitives (j : J) := local_primitive_of_closed_coefficients oW (g j)
    (smoothG j) (closedG j) hxW
  choose V oV hxV VW u hu huAxis using primitives
  let L : Set (Coordinates I) := W ∩ ⋂ j, V j
  have oL : IsOpen L := oW.inter (isOpen_iInter_of_finite oV)
  have hxL : e x ∈ L := ⟨hxW, mem_iInter.mpr hxV⟩
  let combined (z : Coordinates I) : Coordinates J := fun j => u j z
  have smoothCombined : ContDiff ℝ ∞ combined := contDiff_pi.mpr hu
  let primitive := f.symm ∘ (combined ∘ e)
  have smoothPrimitive : ContDiff ℝ ∞ primitive :=
    (f.symm.contDiff.restrict_scalars ℝ).comp (smoothCombined.comp (e.contDiff.restrict_scalars ℝ))
  refine ⟨e ⁻¹' L,oL.preimage e.continuous,hxL,?_,primitive,smoothPrimitive,?_⟩
  · intro y hy
    have base : e.symm (e y) ∈ U := hy.1
    simpa only [e.symm_apply_apply] using base
  · intro y hy v
    have inV (j : J) : e y ∈ V j := mem_iInter.mp hy.2 j
    have inW : e y ∈ W := hy.1
    have axis (j : J) (i : I) :
        dbar (u j) (e y) (Pi.single i 1) =
          eval j (A y (e.symm (Pi.single i 1))) := by
      simpa only [g, e.symm_apply_apply] using huAxis j (e y) (inV j) i
    have all (j : J) (w : Coordinates I) :
        dbar (u j) (e y) w = eval j (A y (e.symm w)) := by
      have split : (∑ i : I, w i • (Pi.single i 1 : Coordinates I)) = w := by
        simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
      rw [← split, map_sum, map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [dbar, antiPart_smul, ← dbar, map_smul, LinearMap.map_smulₛₗ,
        map_smul, axis]
    apply f.injective
    have hde : DifferentiableAt ℝ (combined ∘ e) y :=
      (smoothCombined.comp (e.contDiff.restrict_scalars ℝ)).differentiable (by simp) y
    change f (dbar (f.symm ∘ (combined ∘ e)) y v) = _
    rw [dbar_holomorphic_comp (f := combined ∘ e) (g := f.symm) f.symm.differentiableAt hde,
      f.symm.fderiv, ContinuousLinearEquiv.coe_coe, f.apply_symm_apply,
      dbar_comp_holomorphic (f := combined) (g := e) (smoothCombined.differentiable (by simp) _)
        e.differentiableAt, e.fderiv, ContinuousLinearEquiv.coe_coe]
    funext j
    let read := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) j
    have entry := dbar_holomorphic_comp (f := combined) (g := read) (x := e y) read.differentiableAt
      (smoothCombined.differentiable (by simp) _) (e v)
    rw [read.hasFDerivAt.fderiv] at entry
    change dbar (u j) (e y) (e v) = (dbar combined (e y) (e v)) j at entry
    rw [← entry, all j (e v), e.symm_apply_apply]
    rfl

end FiniteRank

end NonlinearHodge.PaperGeometry.LocalDolbeault