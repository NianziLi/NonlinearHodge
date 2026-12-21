import NonlinearBKNMorphism.Geometry.Correspondence.CompactFlow
import NonlinearBKNMorphism.Geometry.Correspondence.CompactRealCoefficients
import NonlinearBKNMorphism.Geometry.Correspondence.CompactConjugation
import NonlinearBKNMorphism.Geometry.ClassicalBundles.MatrixPrincipal

/-!
# The compact real Lie algebra in matrix coordinates

Real curves in the compact subgroup define a real subspace of the
complex Lie algebra. Each direction exponentiates in the compact
subgroup. The compact real form hypothesis gives the direct sum over
the reals, while polynomial conjugation on the subgroup supplies a
holomorphic equation cutting out the real form near the origin.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism NonlinearBKNMorphism.Graphs.Hamiltonian
open Filter Set
open scoped Topology

variable (G : ReductiveGroup) (K : Subgroup G.Points)

local notation "M" => (Slot G.n → ℂ)

private theorem tangent_add {a b : M} (ha : G.Tangent K a) (hb : G.Tangent K b) :
    G.Tangent K (a + b) := by
  obtain ⟨c,hc,hcK,dc⟩ := ha
  obtain ⟨d,hd,hdK,dd⟩ := hb
  refine ⟨fun t => c t * d t,by simp [hc,hd],fun t => K.mul_mem (hcK t) (hdK t),?_⟩
  let T : M →ₗ[ℝ] M →L[ℝ] M := {
    toFun x := (G.ambientMul x).restrictScalars ℝ
    map_add' := by intro x y; ext z; simp
    map_smul' := by intro r x; ext z; simp }
  let L := T.toContinuousLinearMap
  have he := (L.hasFDerivAt.comp_hasDerivAt 0 dc).clm_apply dd
  change HasDerivAt (fun t => G.ambientMul (G.coord (c t)) (G.coord (d t)))
    (G.ambientMul a (G.coord (d 0)) + G.ambientMul (G.coord (c 0)) b) 0 at he
  simpa only [hd,hc,G.ambientMul_one,G.one_ambientMul,G.ambientMul_coord] using he

private theorem tangent_real (r : ℝ) {a : M} (ha : G.Tangent K a) :
    G.Tangent K (r • a) := by
  obtain ⟨c,hc,hcK,dc⟩ := ha
  let g := fun t : ℝ => r*t
  have hg : HasDerivAt g r 0 := by simpa [g] using (hasDerivAt_id' (0 : ℝ)).const_mul r
  refine ⟨fun t => c (g t),by simp [g,hc],fun t => hcK _,?_⟩
  have h : HasDerivAt (fun t => G.coord (c t)) a (g 0) := by simpa [g] using dc
  exact h.scomp 0 hg

def compactLie : Submodule ℝ G.Lie where
  carrier := {v | G.Tangent K v.val}
  zero_mem' := ⟨fun _ => 1,rfl,fun _ => K.one_mem,hasDerivAt_const _ _⟩
  add_mem' := fun ha hb => G.tangent_add K ha hb
  smul_mem' := fun r _ ha => G.tangent_real K r ha

theorem tangent_ambient {x : M} (hx : G.Tangent K x) : x ∈ G.Lie := by
  obtain ⟨c,hc,_,hd⟩ := hx
  intro f hf h
  have hu : HasFDerivAt f (fderiv ℂ f (G.coord 1)) (G.coord (c 0)) := by
    rw [hc]
    exact (hf _).hasFDerivAt
  have he := (hu.restrictScalars ℝ).comp_hasDerivAt 0 hd
  have hz : (f ∘ (fun t => G.coord (c t))) = fun _ => 0 :=
    funext fun t => h _ (mem_range_self _)
  rw [hz] at he
  exact he.unique (hasDerivAt_const _ _)

theorem tangent_all (x : G.Lie) : G.Tangent Set.univ x.val := by
  let γ : ℝ → G.Lie := fun t => t • x
  have hγ : HasDerivAt γ x 0 := by simpa [γ] using (hasDerivAt_id' (0 : ℝ)).smul_const x
  refine ⟨fun t => G.param 1 (γ t),?_,fun _ => mem_univ _,?_⟩
  · change G.matrixExp (γ 0) = (1 : G.MatrixCarrier)
    rw [show γ 0 = 0 by simp [γ],G.matrixExp_zero]
  have hd : HasFDerivAt G.ambientExp (G.Lie.subtypeL.restrictScalars ℝ) (γ 0) := by
    rw [show γ 0 = 0 by simp [γ]]
    exact G.ambientExp_deriv.restrictScalars ℝ
  exact hd.comp_hasDerivAt 0 hγ

theorem compactLie_conjugation (hk : G.CompactRealForm K) :
    CompactConjugation (G.compactLie K) where
  split x := by
    obtain ⟨a,b,ha,hb,h⟩ := (hk.2.1 _).mp (G.tangent_all x)
    exact ⟨⟨a,G.tangent_ambient K ha⟩,⟨b,G.tangent_ambient K hb⟩,ha,hb,Subtype.ext h⟩
  real x hx hix := Subtype.ext (hk.2.2 _ hx hix)

theorem compactLie_exp (hk : G.CompactRealForm K) (x : G.Lie) (hx : x ∈ G.compactLie K) :
    G.param 1 x ∈ K := by
  simpa using G.real_exp_mem K hk x hx 1

theorem compactLie_conjugate_polynomial (hk : G.CompactRealForm K) :
    ∃ p : G.Lie → M, Differentiable ℂ p ∧
      ∀ v, G.param 1 v ∈ K → p v = star (G.ambientExp v) := by
  let _ := G.subgroupTopology K
  let _ := G.subgroup_topologicalGroup K
  let _ := G.subgroup_compactSpace K hk.1
  have hc := G.subgroup_coord_continuous K
  choose P hP using fun i => CompactCoefficients.coord_star G K.subtype hc i
  refine ⟨fun v i => MvPolynomial.eval (G.ambientExp v) (P i),?_,?_⟩
  · exact differentiable_pi.mpr fun i => (G.polynomial_diff (P i)).comp G.ambientExp_diff
  intro v hv
  funext i
  exact hP i ⟨G.param 1 v,hv⟩

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
