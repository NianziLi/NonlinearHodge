import ComplexFiberBundle.Geometry.PeriodMaps.ReesIncidence

/-! Isomonodromy along a holomorphic test map in a fixed, nonzero
parameter fiber, using the logarithmic de Rham class of the test family. -/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.Rees
variable {k : ℕ}


variable {S E I : Type*} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : S → HodgeFiber k}
    (c : Frame E A) {x : E} {z w : E → Pair k}

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {y : G} {σ : G → E} {Z : G → Pair k} {t : ℂ}

def logarithm (t : ℂ) (x : E) : Pair k →L[ℂ] H k :=
  ((-t⁻¹) • (c.loc x).j.comp (ContinuousLinearMap.fst ℂ (D k) (D k))) +
    (c.loc x).t.comp (ContinuousLinearMap.snd ℂ (D k) (D k))

theorem logarithm_apply (t : ℂ) (x : E) (v : Pair k) :
    logarithm c t x v = decode (c.loc x) t (signed v) := by
  simp only [logarithm,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    decode_apply,signed,
    map_neg,neg_smul,smul_neg]
  rfl

theorem logarithm_diff (hx : x ∈ c.base.target) (t : ℂ) :
    DifferentiableAt ℂ (logarithm c t) x :=
  (((c.jhol x hx).clm_comp (differentiableAt_const _)).const_smul (-t⁻¹)).add
    ((c.thol x hx).clm_comp (differentiableAt_const _))

theorem derivative_along (hx : σ y ∈ c.base.target) (hσ : DifferentiableAt ℂ σ y)
    (hZ : DifferentiableAt ℂ Z y) (t : ℂ) (v : G → H k)
    (hv : v =ᶠ[𝓝 y] fun u => decode (c.loc (σ u)) t (signed (Z u))) (ξ : G) :
    fderiv ℂ v y ξ =
      fderiv ℂ (localDR c t (signed ∘ (fun _ => Z y))) (σ y) (fderiv ℂ σ y ξ) +
      logarithm c t (σ y) (fderiv ℂ Z y ξ) := by
  have hm : v =ᶠ[𝓝 y] fun u => (logarithm c t ∘ σ) u (Z u) := by
    filter_upwards [hv] with u he
    rw [he,Function.comp_apply,logarithm_apply]
  have hf : localDR c t (signed ∘ (fun _ => Z y)) = fun u => logarithm c t u (Z y) := by
    funext u
    exact (logarithm_apply c t u (Z y)).symm
  have e := logarithm_diff c hx t
  rw [hm.fderiv_eq, hf, fderiv_clm_apply (e.comp y hσ) hZ,
    fderiv_clm_apply e (differentiableAt_const (Z y))]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,fderiv_const_apply,zero_apply,map_zero,zero_add]
  rw [fderiv_comp y e hσ,add_comm]
  rfl

/-- Here Y is the correction relative to the moving section Z. The sum
Y + t DZ(ξ) is its full vertical velocity in the Rees chart. -/
theorem isomonodromy (hx : σ y ∈ c.base.target) (hσ : DifferentiableAt ℂ σ y)
    (hZ : DifferentiableAt ℂ Z y) (ht : t ≠ 0) (v : G → H k)
    (hv : v =ᶠ[𝓝 y] fun u => decode (c.loc (σ u)) t (signed (Z u)))
    (ξ : G) (Y : Pair k) :
    fderiv ℂ v y (t • ξ) + decode (c.loc (σ y)) t (signed Y) = 0 ↔
      Y + t • fderiv ℂ Z y ξ = matrix c (σ y) (Z y) (fderiv ℂ σ y ξ) t := by
  have hq := horizontal_iff c hx (differentiableAt_const (Z y)) (fderiv ℂ σ y ξ) ht
    (Y + t • fderiv ℂ Z y ξ)
  rw [Horizontal,constant_lift c hx,← logarithm_apply,map_add,map_smul (logarithm c t (σ y))] at hq
  rw [derivative_along c hx hσ hZ t v hv,← logarithm_apply,
    map_smul (fderiv ℂ σ y),map_smul (fderiv ℂ Z y),map_smul (logarithm c t (σ y)),add_assoc,add_comm (t • logarithm _ _ _ _)]
  exact hq

end ComplexFiberBundle.Geometry.PeriodMaps.Rees
end
