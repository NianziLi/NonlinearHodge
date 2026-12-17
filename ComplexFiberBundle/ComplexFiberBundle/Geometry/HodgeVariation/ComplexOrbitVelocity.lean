import ComplexFiberBundle.Geometry.HodgeVariation.ActualOrbitVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P S E G ι : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {U : Set B}
    {K : ι → B × E → B →L[ℝ] E}
    {J : ι → B × E → E →L[ℝ] E} {Φ : ι → B × E → E →L[ℝ] Z}
    {b : B}


theorem I_square (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U)
    (w : Values A Z) : I A J b (I A J b w) = -w := by
  funext i x u
  obtain ⟨C,_⟩ := h.coordinates b hb i x.val x.property
  apply Prod.ext
  · have he := congrArg Prod.snd (C.square (0,(w i x u).1))
    simp only [total,map_zero,smul_zero,zero_add] at he
    exact he
  · change Complex.I • Complex.I • (w i x u).2 = -(w i x u).2
    rw [smul_smul,Complex.I_mul_I,neg_smul,one_smul]

theorem J_field (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U)
    {X : ι → E → E} (hx : Field A X) : Field A (fun i x => J i (b,x) (X i x)) := by
  constructor
  · intro i x ht
    have d : ContDiffAt ℝ ∞ (fun y : E => (b,y)) x := by fun_prop
    have e := ((h.smooth b hb i x ht).2.1.comp x d).clm_apply
      ((hx.smooth i).contDiffAt ((A.c i).open_target.mem_nhds ht))
    exact e.contDiffWithinAt
  · intro i j x ht hy
    have e := congrArg Prod.snd (h.transition b hb i j x ht hy (0,X i x))
    simpa only [total,tangentChange,map_zero,zero_add,hx.natural i j x ht hy] using e
  · intro i g x ht
    have e := congrArg Prod.snd (h.rightHolomorphic b hb i g x ht (0,X i x))
    simpa only [total,map_zero,zero_add,hx.inv i g x ht] using e

/-- The orbit space is invariant by the genuine pointwise complex
structure. In particular one need not enlarge it to a complex span. -/
theorem I_preserves (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U) :
    LinearMap.range (orbitMap A J Φ b) ≤
      (LinearMap.range (orbitMap A J Φ b)).comap (I A J b) := by
  rintro _ ⟨X,rfl⟩
  have hx : Field A X.val := X.property
  refine ⟨⟨_,J_field h hb hx⟩,?_⟩
  funext i x u
  obtain ⟨C,_⟩ := h.coordinates b hb i x.val x.property
  have e := h.smooth b hb i x.val x.property
  exact infinitesimalPair_complex (C.toAdapted 0) (e.2.1.differentiableAt (by simp))
    (e.2.2.differentiableAt (by simp)) (fieldD X i x) u

abbrev OrbitQuotient (A : Atlas P E S G ι) (J : ι → B × E → E →L[ℝ] E)
    (Φ : ι → B × E → E →L[ℝ] Z) (b : B) :=
  Values A Z ⧸ LinearMap.range (orbitMap A J Φ b)

def quotientI (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U) :
    OrbitQuotient A J Φ b →ₗ[ℝ] OrbitQuotient A J Φ b :=
  Submodule.mapQ _ _ (I A J b) (I_preserves h hb)

theorem quotientI_square (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U)
    (q : OrbitQuotient A J Φ b) : quotientI h hb (quotientI h hb q) = -q := by
  obtain ⟨w,rfl⟩ := (LinearMap.range (orbitMap A J Φ b)).mkQ_surjective q
  change (LinearMap.range (orbitMap A J Φ b)).mkQ (I A J b (I A J b w)) = _
  rw [I_square h hb,map_neg]

def classSpeed (A : Atlas P E S G ι) (J : ι → B × E → E →L[ℝ] E)
    (Φ : ι → B × E → E →L[ℝ] Z) (b : B) :
    B →ₗ[ℝ] OrbitQuotient A J Φ b :=
  (LinearMap.range (orbitMap A J Φ b)).mkQ.comp (speed A J Φ b)

theorem classSpeed_complex [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S]
    (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U) (v : B) :
    classSpeed A J Φ b (Complex.I • v) = quotientI h hb (classSpeed A J Φ b v) := by
  let L := LinearMap.range (orbitMap A J Φ b)
  have hz : L.mkQ (orbitMap A J Φ b ⟨orbitField K b v,induced h hb v⟩) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨_,rfl⟩
  rw [defect_eq h hb,map_sub,sub_eq_zero] at hz
  exact hz.symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TensorJet
end
