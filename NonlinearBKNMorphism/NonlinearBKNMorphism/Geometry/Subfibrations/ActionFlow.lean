import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalLie
import NonlinearBKNMorphism.Geometry.KahlerFibrations.GeneralExponentialChart
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import NonlinearBKNMorphism.Geometry.Subfibrations.Stabilizer

/-!
# Global flows of infinitesimal actions

For a finite-dimensional complex Lie group the normalized exponential
gives a real one-parameter group for every Lie algebra element. We
differentiate the inverse orbit at time zero and translate time using
the group law. This gives a complete integral curve on an arbitrary
smooth space of the action.
-/

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology
open NonlinearBKNMorphism.Coupling.Associated

namespace NonlinearBKNMorphism.Subfibrations

theorem real_mfderiv_complex {L E G X : Type*}
    [NormedAddCommGroup L] [NormedSpace ℂ L] [NormedSpace ℝ L] [IsScalarTower ℝ ℂ L]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace G] [ChartedSpace L G] [TopologicalSpace X] [ChartedSpace E X]
    {f : G → X} {x : G} (hc : MDifferentiableAt 𝓘(ℂ,L) 𝓘(ℂ,E) f x)
    (hr : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,E) f x) (v : L) :
    mfderiv 𝓘(ℝ,L) 𝓘(ℝ,E) f x v = mfderiv 𝓘(ℂ,L) 𝓘(ℂ,E) f x v := by
  let a := chartAt L x x
  let g := chartAt E (f x) ∘ f ∘ (chartAt L x).symm
  have h : DifferentiableWithinAt ℂ g (Set.range (id : L → L)) a :=
    hc.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id,differentiableWithinAt_univ] at h
  unfold mfderiv
  rw [ite_eq_left hr,ite_eq_left hc]
  change fderivWithin ℝ g (Set.range (id : L → L)) a v =
    fderivWithin ℂ g (Set.range (id : L → L)) a v
  rw [Set.range_id,fderivWithin_univ,fderivWithin_univ,(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

namespace ActionFlow

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [Group G] [TopologicalSpace G] [ChartedSpace L G]

local notation "Iₗ" => 𝓘(ℝ,L)
local notation "R" => 𝓘(ℝ,ℝ)


/-- Real one-parameter subgroup, with its prescribed velocity at zero. -/
structure Line (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace L G] (a : L) where
  path : ℝ → G
  zero : path 0 = 1
  add : ∀ t s, path (t+s) = path t * path s
  velocity : HasMFDerivAt R Iₗ path 0 (ContinuousLinearMap.toSpanSingleton ℝ a)

section Complex
variable [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L] [FiniteDimensional ℂ L]
    [LieGroup 𝓘(ℂ,L) ∞ G]

omit [FiniteDimensional ℂ L] in
theorem realLie : LieGroup Iₗ ∞ G := by
  let _ : ChartedSpace (L × L) (G × G) := prodChartedSpace L G L G
  have h : LieGroup 𝓘(ℂ,L) ∞ G := inferInstance
  refine {
    toIsManifold := realAtlasOfComplex _ _
    contMDiff_mul := ?_
    contMDiff_inv := smooth_of_complex h.contMDiff_inv }
  have hm := h.contMDiff_mul
  rw [← modelWithCornersSelf_prod] at hm ⊢
  exact smooth_of_complex hm

/-- Obtain an actual subgroup, even if the complex group is disconnected. -/
def exponential (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace L G]
    [LieGroup 𝓘(ℂ,L) ∞ G] (a : L) : Line G a := by
  have h : Nonempty (Line G a) := by
    obtain ⟨c,hv,hd,_,hadd⟩ := ComplexFiberBundle.Algebra.LieGroups.generalExponentialChart L G
    refine ⟨⟨fun t => c.exp (t • a),?_,?_,?_⟩⟩
    · rw [zero_smul,c.exp_zero]
    · intro s t
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (s+t),
        RCLike.real_smul_eq_coe_smul (K := ℂ) s,
        RCLike.real_smul_eq_coe_smul (K := ℂ) t,RCLike.ofReal_add]
      exact hadd a s t
    · have h₀ := ((smooth_of_complex (holomorphic_smooth hd)) 0).mdifferentiableAt (by simp)
      have he : HasMFDerivAt Iₗ Iₗ c.exp 0 (ContinuousLinearMap.id ℝ L) := by
        refine h₀.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
        exact (real_mfderiv_complex (hd 0) h₀ v).trans (hv v)
      let f := ContinuousLinearMap.toSpanSingleton ℝ a
      have h₁ : HasMFDerivAt Iₗ Iₗ c.exp (f 0) (ContinuousLinearMap.id ℝ L) := by
        rw [map_zero]
        exact he
      exact h₁.comp 0 f.hasFDerivAt.hasMFDerivAt
  exact h.some

end Complex


namespace Line

variable {a : L} (q : Line G a)
    {X E : Type*} [MulAction G X]

def flow (t : ℝ) (x : X) := (q.path t)⁻¹ • x

theorem flow_zero (x : X) : q.flow 0 x = x := by
  simp only [flow,q.zero,inv_one,one_smul]

theorem flow_add (t s : ℝ) (x : X) : q.flow (t+s) x = q.flow s (q.flow t x) := by
  simp only [flow,q.add,mul_inv_rev,mul_smul]

theorem flow_inv (t : ℝ) (x : X) : q.flow t (q.flow (-t) x) = x := by
  rw [← q.flow_add,neg_add_cancel,q.flow_zero]

variable [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [LieGroup 𝓘(ℝ,L) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ X] [ContMDiffSMul 𝓘(ℝ,L) 𝓘(ℝ,E) ∞ G X]

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem isIntegralCurve (x : X) :
    IsMIntegralCurve (I := 𝓘(ℝ,E)) (fun t => q.flow t x) (fun y : X => fundamental G L E y a) := by
  intro t
  let z := q.flow t x
  let h : ℝ → ℝ := fun s => s - t
  have hh : HasMFDerivAt R R h t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  have ht : h t = 0 := sub_self t
  have hu : HasMFDerivAt R 𝓘(ℝ,L) q.path (h t) (ContinuousLinearMap.toSpanSingleton ℝ a) := by
    rw [ht]
    exact q.velocity
  let f := fun g : G => g⁻¹ • z
  have hv := (smooth_inverse_orbit (L := L) (E := E) (K := G) z).mdifferentiable
    (by simp) (q.path (h t))
  have he : (fun s => q.flow s x) =ᶠ[𝓝 t] f ∘ q.path ∘ h := by
    filter_upwards with s
    change q.flow s x = q.flow (s-t) (q.flow t x)
    rw [← q.flow_add,add_sub_cancel]
  have hd := (hv.hasMFDerivAt.comp t (hu.comp t hh)).congr_of_eventuallyEq he
  apply hd.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  let b : ℝ := r
  change (show E from mfderiv 𝓘(ℝ,L) 𝓘(ℝ,E) f (q.path (h t)) (b • a)) = b • fundamental G L E z a
  rw [ht,q.zero]
  exact map_smul (fundamental G L E z) b a


variable {Y A : Type*} [TopologicalSpace Y] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [ChartedSpace A Y] [IsManifold 𝓘(ℝ,A) 1 Y] [CompleteSpace A]
    {i : Y → X}

theorem preserves_iff (hi : Manifold.IsImmersion 𝓘(ℝ,A) 𝓘(ℝ,E) 2 i)
    (hc : Topology.IsClosedEmbedding i) :
    (∀ t, q.flow t '' range i = range i) ↔
      ∀ y, ∃ w, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,E) i y w = fundamental G L E (i y) a := by
  have hv := (smooth_fundamental (K := G) (Y := X) (E := E) a).of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)
  exact closedImmersion_stabilizer_iff (V := fun y : X => fundamental G L E y a)
    hi hc hv q.flow q.flow_zero q.flow_inv (q.isIntegralCurve (E := E))

end Line

end ActionFlow
end NonlinearBKNMorphism.Subfibrations
