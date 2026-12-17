import ComplexFiberBundle.Geometry.HodgeVariation.SectionTensorEquality
import ComplexFiberBundle.Geometry.HodgeVariation.FullDiskComponents
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
open TensorJet FramedJet CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


open ProductChart

variable {m : ℕ} {κ : Type*} {M : Charts S (Fin 2 → ℝ) κ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (C : Coordinates A H e D) (pr : Principal A M H) (hg : ComplexSemisimple H e)
    (h : HolomorphicPair A F U K R θ)
    (ha : HolomorphicAction F A H U K R θ) (hp : PrincipalHiggs A H e U θ)

    (hb : b ∈ U) {φ : ι → ℂ → Z}
    (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target)

variable (hn : Normal C R θ b φ) (hf : C.UnitFrames)
    (hπ : ∀ i z, z ∈ (j.e i).target →
      A.π ((A.c (C.idx i)).symm (axis H e z)) = (j.e i).symm z)
open MeasureTheory

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include hn hf hπ h pr hg ha hp hb in
/-- In normalized principal frames the complete finite set of Hilbert
measurements separates all nearby *pairs of tensors*. The assertion
does not require that the family itself be injectively parametrized. -/
theorem faithful_array [T2Space Q] [CompactSpace S] (n : ℕ) :
    ∃ (k : ℕ) (i : Fin k → ι) (W : Fin k → Set ℂ) (μ : ∀ a, Measure (W a)),
      (∀ a, CompactSpace (W a)) ∧ (∀ a, IsFiniteMeasure (μ a)) ∧
      (∀ a, Measure.IsOpenPosMeasure (μ a)) ∧ (∀ a, DiskArea (μ a)) ∧
      (∀ a, W a ⊆ (j.e (i a)).target) ∧
      (∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a)) ∧
      ∃ (Y : Base m → FullArray Z μ n) (V : Set (Base m)), Y b = 0 ∧ b ∈ V ∧
        IsOpen V ∧ V ⊆ U ∧
        (∀ t ∈ V, DifferentiableAt ℝ Y t ∧
          FullRows i (Y t) (fun k x => coord C R θ b k (t,x))) ∧
        (∀ v, FullRows i (fderiv ℝ Y b v)
          (fun k x => (C.readJ R b v k x,readΦ C φ R θ b v k x))) ∧
        (∀ v, FullRows i (Complex.I • fderiv ℝ Y b v - fderiv ℝ Y b (Complex.I • v))
          (readValue C φ (orbitMap A R θ b ⟨orbitField K b v,induced h hb v⟩))) ∧
        ∀ t ∈ V, ∀ u ∈ V, Y t = Y u → ∀ k x, x ∈ (A.c k).target →
          R k (t,x) = R k (u,x) ∧ θ k (t,x) = θ k (u,x) := by
  obtain ⟨k,i,W,μ,hW,hμ,hpos,harea,hw,hcov⟩ := compact_domains j
  let _ : ∀ a, CompactSpace (W a) := hW
  let _ : ∀ a, IsFiniteMeasure (μ a) := hμ
  let _ : ∀ a, Measure.IsOpenPosMeasure (μ a) := hpos
  let W' := fun a : Fin k × Component Z => W a.1
  let μ' := fun a : Fin k × Component Z => μ a.1
  let _ : ∀ a, CompactSpace (W' a) := fun a => hW a.1
  let _ : ∀ a, IsFiniteMeasure (μ' a) := fun a => hμ a.1
  obtain ⟨Y,hy,he,hd,hj⟩ := sobolev_orbit C h hb hn (W := W') (fun a => i a.1)
    (fun a => hw a.1) (fun a => projection Z a.2) μ' n
  have hunit : ∀ᶠ t in 𝓝 b, ∀ a, ∀ z ∈ W a, UnitDomain C R b (i a) t z := by
    apply eventually_all.mpr
    intro a
    obtain ⟨V,hb',ho,_,hu⟩ := uniform_unit C h hb (i a)
      (isCompact_iff_compactSpace.mpr (hW a)) (hw a)
    exact (ho.eventually_mem hb').mono fun t ht => hu t ht
  obtain ⟨V,hsub,ho,hv⟩ := mem_nhds_iff.mp (he.and hunit)
  have cont (t) (ht : t ∈ V) (a) :
      ContinuousOn (fun z => coord C R θ b (i a) (t,z)) (W a) := by
    intro z hz
    exact ((smooth_coord C h hb (i a) (hw a hz) (hsub ht).1.1
      ((hsub ht).2 a z hz)).continuousAt.comp (f := fun x : ℂ => (t,x))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have rows (t) (ht : t ∈ V) : FullRows (W := W) (μ := μ) (n := n) i (Y t)
      (fun k x => coord C R θ b k (t,x)) := (hsub ht).1.2.2.1
  refine ⟨k,i,W,μ,hW,hμ,hpos,harea,hw,hcov,Y,V,hy,hv,ho,fun _ ht => (hsub ht).1.1,
    fun t ht => ⟨(hsub ht).1.2.1,rows t ht⟩,hd,hj,?_⟩
  intro t ht u hu heq
  apply equal_from_sections h hp (hsub ht).1.1 (hsub hu).1.1
  intro x
  obtain ⟨a,ha',hz⟩ := hcov x
  let z := j.e (i a) x
  have hz' : z ∈ W a := interior_subset hz
  have hd' := hw a hz'
  refine ⟨C.idx (i a),axis H e z,C.mem _ _ hd',
    (hπ _ _ hd').trans ((j.e _).left_inv ha'),?_⟩
  have hrow : FullRows (W := W) (μ := μ) (n := n) i (Y t)
      (fun k x => coord C R θ b k (u,x)) := by
    rw [heq]
    exact rows u hu
  have he' := (rows t ht).eq hrow (cont t ht) (cont u hu) a hz'
  have hpairs (v : Base m) (hv : v ∈ U) :
      AxisPair (chartJ C R (i a) v z) (chartForm C θ (i a) v z) :=
    ⟨fun y => (laws h hv (C.mem _ _ hd') y).1,fun y => (laws h hv (C.mem _ _ hd') y).2,
      axis_vertical pr hg ha hp (C.mem _ _ hd') (hf _ _ hd') hv⟩
  exact (hpairs b hb).unique (hn.complex _ _ hd') (hpairs t (hsub ht).1.1)
    (hpairs u (hsub hu).1.1) ((hsub ht).2 a z hz') ((hsub hu).2 a z hz') he'

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end
