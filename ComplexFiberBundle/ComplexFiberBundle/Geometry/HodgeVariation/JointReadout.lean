import ComplexFiberBundle.Geometry.HodgeVariation.VelocityTransition
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}

theorem zero_joint (s : semiharmonicTriples P)
    (h : ∀ x : X, ∃ k, x ∈ (j.e k).source ∧
      s.val.1 k (j.e k x) = 0 ∧ s.val.2.1.val k (j.e k x) = 0 ∧
      s.val.2.2.val k (j.e k x) = 0) :
    jointClass P s = 0 := by
  have hs : ∀ i z, z ∈ (j.e i).target →
      s.val.1 i z = 0 ∧ s.val.2.1.val i z = 0 ∧ s.val.2.2.val i z = 0 := by
    intro i z hz
    let x := (j.e i).symm z
    have hi : x ∈ (j.e i).source := (j.e i).map_target hz
    obtain ⟨k,hk,hm,hb,ha⟩ := h x
    obtain ⟨m,b,a,_,hs⟩ := s.property
    rw [hs] at hm hb ha ⊢
    change m.v k (j.e k x) = 0 at hm
    change b.val k (j.e k x) = 0 at hb
    change a.val k (j.e k x) = 0 at ha
    change m.v i z = 0 ∧ b.val i z = 0 ∧ a.val i z = 0
    rw [show z = j.e i x from ((j.e i).right_inv hz).symm]
    refine ⟨?_,?_,?_⟩
    · apply mul_left_cancel₀ (right_ne_zero_of_mul_eq_one
        (OrbitDefect.FramedJet.Coordinates.jac_chain i k x hi hk))
      rw [m.law i k x hi hk,hm,mul_zero,mul_zero]
    · rw [b.property.2.2 i k x hi hk,hb,map_zero,smul_zero]
    · rw [a.property.2.2 i k x hi hk,ha,map_zero,smul_zero]
  change (jointGauges P).mkQ (fromSemiharmonic P s) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  obtain ⟨V,u,hu⟩ := (show IsJointGauge P 0 from (jointGauges P).zero_mem)
  refine ⟨V,u,fun i z hz => ?_⟩
  obtain ⟨hm,hb,ha⟩ := hs i z hz
  change ScalarBar (V.v i) z (s.val.1 i z) ∧
    DbarAt (u.val i) z (s.val.2.1.val i z - ⁅adjointPart P i z,V.v i z • higgsPart P i z⁆) ∧
    ChernAt P i (fun w => V.v i w • higgsPart P i w) z
      (s.val.2.2.val i z - ⁅higgsPart P i z,u.val i z⁆)
  rw [hm,hb,ha]
  exact hu i z hz

abbrev Row (L : Type*) [LieRing L] [LieAlgebra ℂ L] :=
  Option (Bool × Fin (Module.finrank ℂ L))

def value (s : semiharmonicTriples P) (k : ι) (r : Row L) (z : ℂ) : ℂ :=
  match r with
  | none => s.val.1 k z
  | some (false,l) => (Module.finBasis ℂ L).coord l (s.val.2.1.val k z)
  | some (true,l) => (Module.finBasis ℂ L).coord l (s.val.2.2.val k z)

theorem value_smooth (s : semiharmonicTriples P) (k : ι) (r : Row L)
    (z : ℂ) (hz : z ∈ (j.e k).target) :
    ContDiffAt ℝ ∞ (value s k r) z := by
  rcases r with _|⟨b,l⟩
  · obtain ⟨m,b,a,_,hs⟩ := s.property
    have h : value s k none = m.v k := by funext w; simp [value,hs]
    rw [h]
    exact m.smooth k z hz
  · cases b
    · exact s.val.2.1.property.2.1 k z hz _
    · exact s.val.2.2.property.2.1 k z hz _

theorem value_zero (s : semiharmonicTriples P)
    (h : ∀ x : X, ∃ k, x ∈ (j.e k).source ∧ ∀ r, value s k r (j.e k x) = 0) :
    jointClass P s = 0 := by
  apply zero_joint
  intro x
  obtain ⟨k,hk,hr⟩ := h x
  refine ⟨k,hk,hr none,?_,?_⟩
  · apply (Module.finBasis ℂ L).ext_elem_iff.mpr
    intro l
    rw [map_zero]
    exact hr (some (false,l))
  · apply (Module.finBasis ℂ L).ext_elem_iff.mpr
    intro l
    rw [map_zero]
    exact hr (some (true,l))

variable {α : Type} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]

def readRows (P : HiggsData J) (i : α → ι)
    (hw : ∀ a, W a ⊆ (j.e (i a)).target) :
    semiharmonicTriples P →ₗ[ℂ] (∀ a : α, Row L → ContinuousMap (W a) ℂ) where
  toFun s a r := ⟨fun z => value s (i a) r z.val,continuous_iff_continuousAt.mpr fun z =>
    (value_smooth s (i a) r _ (hw a z.property)).continuousAt.comp
      continuous_subtype_val.continuousAt⟩
  map_add' s t := by
    funext a r
    apply ContinuousMap.ext
    intro z
    change value (s + t) (i a) r z.val = value s (i a) r z.val + value t (i a) r z.val
    rcases r with _|⟨b,l⟩
    · rfl
    · cases b
      · exact map_add ((Module.finBasis ℂ L).coord l) _ _
      · exact map_add ((Module.finBasis ℂ L).coord l) _ _
  map_smul' c s := by
    funext a r
    apply ContinuousMap.ext
    intro z
    change value (c • s) (i a) r z.val = c • value s (i a) r z.val
    rcases r with _|⟨b,l⟩
    · rfl
    · cases b
      · exact map_smul ((Module.finBasis ℂ L).coord l) c _
      · exact map_smul ((Module.finBasis ℂ L).coord l) c _

theorem finite_of_precompact {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (A : V →ₗ[ℂ] E)
    (hi : Function.Injective A) (h : IsCompact (closure (range A ∩ Metric.closedBall 0 1))) :
    FiniteDimensional ℂ V := by
  have ht : TotallyBounded (Metric.closedBall (0 : A.range) 1) := by
    apply (totallyBounded_preimage (f := (Subtype.val : A.range → E))
      isUniformEmbedding_subtype_val.isUniformInducing h.totallyBounded).subset
    intro y hy
    exact subset_closure ⟨y.property,hy⟩
  let _ : FiniteDimensional ℂ A.range :=
    FiniteDimensional.of_totallyBounded_nhds_zero ℂ (Metric.closedBall_mem_nhds _ one_pos) ht
  exact FiniteDimensional.of_injective A.rangeRestrict
    (fun x y h => hi (congrArg Subtype.val h))

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
