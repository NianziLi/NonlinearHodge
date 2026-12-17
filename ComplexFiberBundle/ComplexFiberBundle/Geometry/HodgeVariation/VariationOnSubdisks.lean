import ComplexFiberBundle.Geometry.HodgeVariation.ActualDiskKS
import ComplexFiberBundle.Geometry.HodgeVariation.LiftVariation
import ComplexFiberBundle.Geometry.HodgeVariation.DiskRefinement

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
namespace DiskRefinement

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type}
  {D : CurveDisks X ι} {J : Type} [Fintype J] {P : LocalDirections D J}
  {A : Type*} {V : A → Set X} {σ : Type} [Fintype σ]
  (F : DiskRefinement D P.center P.domain V σ)
  (E : P.cover.Embeddings)


def refinement : P.Refinement σ where
  idx := F.index
  V := fun i => (F.disks.d i).inner (1/4)
  incl := by
    intro i x hx
    exact (F.sub i ⟨hx.1,ball_subset_closedBall
      (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 2) hx.2)⟩).1
  op := fun i => (F.disks.d i).open_inner _
  all := F.disks.cover

def coefficient (u : σ → DiskAlgebra) (i : σ) (x : X) :=
  eval (F.disks.e i x) (u i) * F.scale i

omit [Fintype σ] in
theorem coeff_hol (u : σ → DiskAlgebra) (i : σ) (x : X) (hx : x ∈ F.refinement.V i) :
    AnalyticAt ℂ (F.coefficient u i ∘ (D.e (P.center (F.index i))).symm)
      (D.e (P.center (F.index i)) x) := by
  let e := D.e (P.center (F.index i))
  have hm : x ∈ e.source := center_source _ (F.refinement.incl i hx)
  have hz : F.disks.e i x ∈ ball (0:ℂ) 1 := ball_subset_ball
    (by norm_num : (1:ℝ)/4 ≤ 1) (show F.disks.e i x ∈ ball (0:ℂ) (1/4) from hx.2)
  have hh := (disk_hol (u i)).analyticOnNhd isOpen_ball _ hz
  rw [F.chart_apply] at hh
  have ha : AnalyticAt ℂ (F.φ i) (e x) := by
    simp_rw [show ⇑(F.φ i) = fun z => (z-F.center i) * (F.scale i)⁻¹ from funext (F.φ_apply i)]
    exact (analyticAt_id.sub analyticAt_const).mul analyticAt_const
  have hs : AnalyticAt ℂ (fun _ : ℂ => F.scale i) (e x) := analyticAt_const
  apply ((hh.comp ha).mul hs).congr
  filter_upwards [e.open_target.mem_nhds (e.map_source hm)] with z hz
  change eval (F.φ i z) (u i) * F.scale i = eval (F.disks.e i (e.symm z)) (u i) * F.scale i
  rw [F.chart_apply,show D.e (P.center (F.index i)) (e.symm z) = z from e.right_inv hz]

def target (i j : σ) :=
  F.rebase (fun r s => Prod.snd ∘ E.changeMap s r) i j

omit [Fintype σ] in
theorem derivative_target (i j : σ) {x : X}
    (hi : x ∈ F.refinement.V i) (hj : x ∈ F.refinement.V j) (b : J → ℂ) (z : ℂ) :
    fderiv ℂ (F.target E i j) (0,F.disks.e j x) (b,z) * F.scale i =
      P.cover.velocity (F.index i) x b + D.frame (P.center (F.index i)) (P.center (F.index j)) x *
        (z * F.scale j - P.cover.velocity (F.index j) x b) := by
  let r := F.index i
  let s := F.index j
  let y : (J → ℂ) × ℂ := (0,F.disks.e j x)
  let a := ContinuousLinearMap.fst ℂ (J → ℂ) ℂ
  let c := ContinuousLinearMap.snd ℂ (J → ℂ) ℂ
  let h₀ := fun p : (J → ℂ) × ℂ => (p.1,p.2 * F.scale j + F.center j)
  have he : h₀ y = (0,D.e (P.cover.index s) x) := by
    change ((0:J → ℂ), F.disks.e j x * F.scale j + F.center j) = _
    rw [← F.φ_symm_apply,F.chart_apply,Homeomorph.symm_apply_apply]
    rfl
  have hh := E.analytic_transition s r E.zero (F.refinement.incl j hj) (F.refinement.incl i hi)
  rw [E.formula,map_zero,zero_mul,add_zero,← he] at hh
  have hf : HasFDerivAt (Prod.snd ∘ E.changeMap s r) (E.changeD s r x) (h₀ y) := by
    have hg := c.hasFDerivAt.comp (h₀ y) hh.differentiableAt.hasFDerivAt
    rw [he] at hg ⊢
    exact hg
  have h₁ := a.hasFDerivAt (x := y) |>.prodMk
    ((((hasDerivAt_id y.2).mul_const (F.scale j)).add_const (F.center j)).hasFDerivAt.comp
      y c.hasFDerivAt)
  have h₂ := ((((hasDerivAt_id ((E.changeMap s r (h₀ y)).2)).sub_const (F.center i)).mul_const
    (F.scale i)⁻¹).hasFDerivAt.comp y (hf.comp y h₁))
  have eq : F.target E i j = fun p =>
      ((E.changeMap s r (h₀ p)).2 - F.center i) * (F.scale i)⁻¹ := by
    funext p
    unfold target rebase
    rw [F.φ_apply,F.φ_symm_apply]
    rfl
  rw [eq]
  change fderiv ℂ ((fun t => (id t - F.center i) * (F.scale i)⁻¹) ∘
    (Prod.snd ∘ E.changeMap s r) ∘ h₀) y (b,z) * F.scale i = _
  rw [h₂.fderiv]
  simp only [one_mul]
  change E.changeD s r x (b,z * F.scale j) * (F.scale i)⁻¹ * F.scale i = _
  rw [mul_assoc,inv_mul_cancel₀ (F.ne i),mul_one]
  exact E.changeD_apply s r (F.refinement.incl j hj) (F.refinement.incl i hi) _ _


variable [T2Space X]

theorem linearized_comparison
    (C : (J → ℂ) →L[ℂ] ↥F.disks.tangentAtlas.cocycles)
    (hc : ∀ b i j z, z ∈ F.disks.overlap i j →
      F.disks.tangentAtlas.get i j z (C b).val =
        fderiv ℂ (F.target E i j) (0,F.disks.w i j z) (b,0))
    (hg : ∀ i j z, z ∈ F.disks.overlap i j →
      fderiv ℂ (F.target E i j) (0,F.disks.w i j z) (0,1) = F.disks.g i j z)
    {b : J → ℂ} {u : σ → DiskAlgebra} (he : C b = F.disks.tangentAtlas.delta u) :
    F.refinement.Lifts b (F.coefficient u) := by
  refine ⟨F.coeff_hol u,?_⟩
  intro j i x hj hi
  have hz : F.disks.e i x ∈ F.disks.overlap i j := by
    refine ⟨ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hi.2),?_⟩
    change (F.disks.e i).symm (F.disks.e i x) ∈ (F.disks.d j).core (3/4)
    rw [(F.disks.e i).left_inv hi.1]
    exact ⟨hj.1,ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 3/4) hj.2)⟩
  let z := F.disks.e i x
  let t := F.disks.e j x
  let f := fderiv ℂ (F.target E i j) (0,t)
  have ht : F.disks.w i j z = t := congrArg (F.disks.e j) ((F.disks.e i).left_inv hi.1)
  have hh := hc b i j z hz
  rw [he,ht] at hh
  change F.disks.tangentAtlas.get i j z (F.disks.tangentAtlas.coboundary u) = f (b,0) at hh
  rw [F.disks.tangentAtlas.formula _ i j hz] at hh
  change eval z (u i) - F.disks.g i j z * eval (F.disks.w i j z) (u j) = _ at hh
  rw [ht] at hh
  have hv := hg i j z hz
  rw [ht] at hv
  have ha : f (b,eval t (u j)) = eval z (u i) := by
    have hp : ((b,eval t (u j)) : (J → ℂ) × ℂ) =
        (b,0) + eval t (u j) • ((0,1) : (J → ℂ) × ℂ) := by ext <;> simp
    rw [hp,map_add,map_smul,← hh,show f (0,1) = _ from hv,smul_eq_mul,mul_comm (eval t (u j)),
      sub_add_cancel]
  change eval z (u i) * F.scale i = _
  rw [← ha]
  exact F.derivative_target E i j hi hj b _

/-- Changing both the disk cover and the disk radii preserves the
augmented derivative isomorphism for the overlap equations. -/
theorem augmented_derivative [Fintype ι] [CompactSpace X]
    (h : ComplexAtlas X) {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g)
    (hfin : Module.finrank ℂ (J → ℂ) = Module.finrank ℂ F.disks.tangentAtlas.H1)
    (L : ((ι → DiskAlgebra) × (J → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k)))
    (C : (J → ℂ) →L[ℂ] ↥F.disks.tangentAtlas.cocycles)
    (hc : ∀ b i j z, z ∈ F.disks.overlap i j →
      F.disks.tangentAtlas.get i j z (C b).val =
        fderiv ℂ (F.target E i j) (0,F.disks.w i j z) (b,0))
    (hv : ∀ i j z, z ∈ F.disks.overlap i j →
      fderiv ℂ (F.target E i j) (0,F.disks.w i j z) (0,1) = F.disks.g i j z) :
    ∃ A : ((σ → DiskAlgebra) × (J → ℂ)) ≃L[ℂ] ↥F.disks.tangentAtlas.cocycles,
      ∀ x, A x = F.disks.tangentAtlas.delta x.1 - C x.2 := by
  obtain ⟨hd,hf,_⟩ := F.disks.tangent_parameters h hg h2
  let _ : FiniteDimensional ℂ F.disks.tangentAtlas.H1 := hf
  apply lift_variation _ C hfin hd
  intro b u he
  exact ((F.linearized_comparison E C hc hv he).vanish E L hL).1

end DiskRefinement
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
