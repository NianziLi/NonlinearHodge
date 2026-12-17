import ComplexFiberBundle.Geometry.HodgeVariation.FlowJetDerivative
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

variable (hn : Normal C R θ b φ)
open MeasureTheory
variable {α : Type*} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
    {r : ℝ} {ψ : ℝ → Q → Q} {χ : ℝ → S → S}

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include hn in
theorem flow_component [T2Space Q] [CompactSpace S] (v : Base m)
    (hf : BundleFlow A (orbitField K b v) r ψ χ)
    {W₀ : Set ℂ} [CompactSpace W₀] (hs : W₀ ⊆ (j.e i).target)
    (l : ((ℂ × Z) × Z) →L[ℂ] ℂ)
    (μ : Measure W₀) [IsFiniteMeasure μ] (n : ℕ) :
    ∃ Y : ℝ → PiLp 2 (fun _ : Index n => Lp ℂ 2 μ), DifferentiableAt ℝ Y 0 ∧
      (∀ᶠ t in 𝓝 0, ∀ r, ∀ᵐ z : W₀ ∂μ, Y t r z = spatial (dirs r)
        (fun x => l (pathCoord C R θ b ψ i (t,x))) z.val) ∧
      ∀ r, ∀ᵐ z : W₀ ∂μ, fderiv ℝ Y 0 1 r z = spatial (dirs r)
        (fun x => l (readValue C φ (orbitMap A R θ b
          ⟨orbitField K b v,induced h hb v⟩) i x)) z.val := by
  let X : fields A := ⟨orbitField K b v,induced h hb v⟩
  let f := l ∘ pathCoord C R θ b ψ i
  have hw : IsCompact W₀ := isCompact_iff_compactSpace.mpr inferInstance
  have hl : ContDiff ℝ ∞ l := l.contDiff.restrict_scalars ℝ
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ W₀, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f (t,w) := by
    apply hw.eventually_forall_of_forall_eventually
    intro z hz
    have hd : ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ f p :=
      (path_coord_smooth C h hb i (hs hz) (X := X) hf).mono fun p hp =>
        hl.contDiffAt.comp p hp
    filter_upwards [hd.eventually_nhds] with p hp
    exact (show ContinuousAt (fun x => (p.1,x)) p.2 from
      continuousAt_const.prodMk continuousAt_id).eventually hp
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp he
  obtain ⟨Y,hy⟩ := hasDeriv_square (f := f) (fun t ht => hv ht) μ (@dirs n) ho
  refine ⟨Y,(hy 0 hm).1,(ho.eventually_mem hm).mono (fun t ht => (hy t ht).2.1),?_⟩
  intro q
  filter_upwards [(hy 0 hm).2.2 1 q] with z hz'
  apply hz'.trans
  apply spatial_congr
  filter_upwards [(j.e i).open_target.eventually_mem (hs z.property)] with w hw'
  have hd := (path_coord_smooth C h hb i hw' (X := X) hf).self_of_nhds.differentiableAt
    (by simp)
  have hder := DFunLike.congr_fun
    ((l.restrictScalars ℝ).hasFDerivAt.comp (0,w) hd.hasFDerivAt).fderiv (1,0)
  exact hder.trans (congrArg l (path_defect_derivative C h hb i hw' hn v hf))

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include hn in
theorem flow_sobolev [T2Space Q] [CompactSpace S] (v : Base m)
    (hf : BundleFlow A (orbitField K b v) r ψ χ)
    (i : α → ι) (w : ∀ a, W a ⊆ (j.e (i a)).target)
    (l : α → ((ℂ × Z) × Z →L[ℂ] ℂ))
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ) :
    ∃ Y : ℝ → JetSpace μ n, Y 0 = 0 ∧ DifferentiableAt ℝ Y 0 ∧
      (∀ᶠ t in 𝓝 0, Rows i l (Y t) (fun k x => pathCoord C R θ b ψ k (t,x))) ∧
      Rows i l (fderiv ℝ Y 0 1)
        (readValue C φ (orbitMap A R θ b ⟨orbitField K b v,induced h hb v⟩)) := by
  choose y hy hy' hd using fun a =>
    flow_component C h hb (i a) hn v hf (w a) (l a) (μ a) n
  let Y := fun t => WithLp.toLp 2 (fun a => y a t)
  have hY : DifferentiableAt ℝ Y 0 := (differentiableAt_piLp 2).mpr hy
  have he : ∀ᶠ t in 𝓝 0, Rows i l (Y t) (fun k x => pathCoord C R θ b ψ k (t,x)) :=
    eventually_all.mpr hy'
  refine ⟨Y,he.self_of_nhds.zero ?_,hY,he,?_⟩
  · intro a z hz
    let X : fields A := ⟨orbitField K b v,induced h hb v⟩
    filter_upwards [(j.e (i a)).open_target.eventually_mem (w a hz)] with x hx
    have hj : ∀ u, pathJ C R b ψ (i a) (0,x) (pathJ C R b ψ (i a) (0,x) u) = -u := by
      rw [(path_initial (R := R) (θ := θ) (b := b) C (i a) hx (X := X) hf).1]
      exact fun u => (laws h hb (C.mem _ _ hx) u).1
    simp [pathCoord,logJ,logForm,factor_center hj]
  · intro a r
    have ha := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Y 0) a).comp 0 hY.hasFDerivAt
    have heq : fderiv ℝ Y 0 1 a = fderiv ℝ (y a) 0 1 :=
      DFunLike.congr_fun (ha.unique (hy a).hasFDerivAt) 1
    rw [heq]
    exact hd a r

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end
