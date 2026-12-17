import ComplexFiberBundle.Geometry.HodgeVariation.NoReflectionPlane

noncomputable section
open Set Filter Module
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Analysis.ComplexAnalysis
open ComplexFiberBundle.Analysis.ComplexAnalysis.RegularInjection

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable {Γ : Type} [Group Γ] [Finite Γ]

/-- A finite-order holomorphic germ tangent to the identity is the
identity germ. Use the sum of its cyclic translates as a local coordinate. -/
theorem finite_flat {x : E} (a : Γ → E → E)
    (ha : ∀ h, AnalyticAt ℂ (a h) x)
    (hone : a 1 =ᶠ[𝓝 x] id)
    (hmul : ∀ h k, a (h * k) =ᶠ[𝓝 x] a h ∘ a k)
    {g : Γ} (hg : a g x = x) (hd : fderiv ℂ (a g) x = ContinuousLinearMap.id ℂ E) :
    a g =ᶠ[𝓝 x] id := by
  let S := fun y => ∑ i ∈ Finset.range (orderOf g), a (g^i) y
  have hs : AnalyticAt ℂ S x := by
    simpa only [S,← Finset.sum_apply] using
      Finset.analyticAt_sum (f := fun i => a (g^i)) (Finset.range (orderOf g)) (fun i _ => ha _)
  have d (i : ℕ) : HasFDerivAt (a (g^i)) (ContinuousLinearMap.id ℂ E) x := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact (hasFDerivAt_id x).congr_of_eventuallyEq hone
    | succ i ih =>
      rw [pow_succ]
      have dg := (ha g).differentiableAt.hasFDerivAt
      rw [hd] at dg
      have dh : HasFDerivAt (a (g^i)) (ContinuousLinearMap.id ℂ E) (a g x) := by rw [hg]; exact ih
      exact (dh.comp x dg).congr_of_eventuallyEq (hmul _ _)
  have hder : HasFDerivAt S (∑ _i ∈ Finset.range (orderOf g), ContinuousLinearMap.id ℂ E) x :=
    HasFDerivAt.fun_sum (A := fun i => a (g^i)) (fun i _ => d i)
  have hinj : Function.Injective (fderiv ℂ S x) := by
    rw [hder.fderiv,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ]
    intro u v h
    have hn : (orderOf g : ℂ) ≠ 0 := by exact_mod_cast (orderOf_pos g).ne'
    exact smul_right_injective E hn h
  obtain ⟨U,hU,hi⟩ := local_injection hs hinj
  have ht : a g ⁻¹' U ∈ 𝓝 x := (ha g).continuousAt (by rwa [hg])
  have hm : ∀ᶠ y in 𝓝 x, ∀ h, a (h * g) y = a h (a g y) :=
    eventually_all.mpr (fun h => hmul h g)
  filter_upwards [ht,hU,hm] with y hy hz hy'
  apply hi hy hz
  have eq := (Finset.sum_range_succ' (fun i => a (g^i) y) (orderOf g)).symm.trans
    (Finset.sum_range_succ (fun i => a (g^i) y) (orderOf g))
  simp only [pow_zero,pow_orderOf_eq_one] at eq
  have he : S (a g y) = S y := by
    unfold S
    simpa only [pow_succ,hy'] using add_right_cancel eq
  exact he

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [Group Γ]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- Finitely many possible local identifications. At a point where
each fixing element acts as the identity germ the class map is injective
in an entire neighborhood. -/
theorem free_injective {x : E} {f : E → F} {U : Set E} (hu : U ∈ 𝓝 x)
    {a : Γ → E → E} (hc : ∀ g, ContinuousAt (a g) x)
    (hid : ∀ g, a g x = x → a g =ᶠ[𝓝 x] id)
    (hf : ∀ y ∈ U, ∀ z ∈ U, f y = f z → ∃ g, a g y = z) :
    ∃ V ∈ 𝓝 x, InjOn f V := by
  have h (g : Γ) : ∃ W ∈ 𝓝 x, ∀ y ∈ W, a g y ∈ W → a g y = y := by
    by_cases hg : a g x = x
    · exact ⟨_,hid g hg,fun _ hy _ => hy⟩
    obtain ⟨V,W,hV,hW,h₁,h₂,h₃⟩ := t2_separation hg
    refine ⟨W ∩ a g ⁻¹' V,inter_mem (hW.mem_nhds h₂) ((hc g) (hV.mem_nhds h₁)),?_⟩
    intro y hy hgy
    exact (Set.disjoint_left.mp h₃ hy.2 hgy.1).elim
  choose W hw hm using h
  refine ⟨U ∩ ⋂ g, W g,inter_mem hu (iInter_mem.mpr hw),?_⟩
  intro y hy z hz he
  obtain ⟨g,rfl⟩ := hf y hy.1 z hz.1 he
  exact (hm g y (mem_iInter.mp hy.2 g) (mem_iInter.mp hz.2 g)).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
