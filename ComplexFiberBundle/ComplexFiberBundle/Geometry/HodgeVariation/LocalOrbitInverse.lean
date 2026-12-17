import ComplexFiberBundle.Geometry.HodgeVariation.RegularityLevelGraph

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G H N P : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    {F : (G × H) × N → N} {F₁ : H × P → P} {j : P →L[ℂ] N}
    {A : G × (H × P) → (G × H) × N}


/-- The holomorphic graph is parametrized before acting by a symmetry. -/
def orbit (A : G × (H × P) → (G × H) × N) (φ : H → P) (p : G × H) : (G × H) × N :=
  A (p.1,(p.2,φ p.2))

theorem Action.on_axis (a : Action F F₁ j A) (y : H) :
    fderiv ℝ A 0 (0,(y,0)) = ((0,y),0) := by
  let i := fun y : H => ((0 : G),y,(0 : P))
  have di := (hasFDerivAt_const (𝕜 := ℝ) (0 : G) (0 : H)).prodMk
    ((hasFDerivAt_id (0 : H)).prodMk (hasFDerivAt_const (0 : P) 0))
  have de := (a.smooth.differentiableAt one_ne_zero).hasFDerivAt.comp (f := i) 0 di
  have df := ((hasFDerivAt_const (𝕜 := ℝ) (0 : G) (0 : H)).prodMk
    (hasFDerivAt_id (0 : H))).prodMk (hasFDerivAt_const (0 : N) 0)
  have e : A ∘ i =ᶠ[𝓝 0] fun y => (((0 : G),y),(0 : N)) := by
    have hi : ContinuousAt (fun y : H => (y,(0 : P))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hi.eventually a.unit] with y hy
    simpa only [i,Function.comp_apply,map_zero] using hy
  exact DFunLike.congr_fun (de.unique (df.congr_of_eventuallyEq e)) y

theorem Action.deriv_action (a : Action F F₁ j A) {φ : H → P} (ho : φ 0 = 0)
    (hs : ContDiffAt ℂ 1 φ 0) (hd : HasFDerivAt φ (0 : H →L[ℂ] P) 0) :
    orbit A φ 0 = 0 ∧ ContDiffAt ℝ 1 (orbit A φ) 0 ∧
    HasFDerivAt (orbit A φ) (ContinuousLinearMap.inl ℝ (G × H) N) 0 := by
  let i := fun p : G × H => (p.1,p.2,φ p.2)
  have hz : i 0 = 0 := by simp [i,ho]
  have hi : ContDiffAt ℝ 1 i 0 :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk
      ((hs.restrict_scalars ℝ).comp (f := Prod.snd) 0 contDiffAt_snd))
  have h₁ : ContDiffAt ℝ 1 A (i 0) := hz.symm ▸ a.smooth
  have dφ := (hd.restrictScalars ℝ).comp (f := Prod.snd (α := G)) 0 hasFDerivAt_snd
  have di := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk dφ)
  have d := (h₁.differentiableAt one_ne_zero).hasFDerivAt.comp (f := i) 0 di
  refine ⟨?_,h₁.comp (f := i) 0 hi,?_⟩
  · change A (i 0) = 0
    rw [hz]
    change A (0,(0 : H × P)) = ((0,0),0)
    simpa using a.unit.self_of_nhds
  · convert d using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro p
    change (p,(0 : N)) = fderiv ℝ A (i 0) (p.1,p.2,0)
    rw [hz,show (p.1,p.2,(0 : P)) = (p.1,(0 : H × P)) + (0,p.2,0) by simp,
      map_add,a.tangent,a.on_axis]
    simp

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
end
