import ComplexFiberBundle.Geometry.HodgeVariation.FullDiskComponents
import ComplexFiberBundle.Geometry.HodgeVariation.SemiHarmonicOrbitJets

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
open CompactJet MeasureTheory
variable (C : Coordinates A H e D) (M : HitchinConnection P D)

/-- The three principal chart coefficients of a joint deformation. -/
def jointRead (s : jointCycles P) (i : ι) (z : ℂ) : (ℂ × Z) × Z :=
  ((s.val.1 i z,C.τ.symm (s.val.2.1 i z - s.val.1 i z • M.A i z)),
    C.τ.symm (s.val.2.2 i z))

omit [FiniteDimensional ℂ L] in
private theorem chartSmooth {u : ℂ → L} {z : ℂ}
    (h : ∀ ℓ : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => ℓ (u w)) z) :
    ContDiffAt ℝ ∞ (fun w => C.τ.symm (u w)) z := by
  let b := Module.finBasis ℂ Z
  let T := b.equivFun.symm.toContinuousLinearEquiv
  have hv : ContDiffAt ℝ ∞ (fun w => b.equivFun (C.τ.symm (u w))) z :=
    contDiffAt_pi.mpr fun j => h ((b.coord j).comp C.τ.symm.toLinearMap)
  have hT : ContDiff ℝ ∞ T := T.toContinuousLinearMap.contDiff.restrict_scalars ℝ
  apply (hT.contDiffAt.comp z hv).congr_of_eventuallyEq
  exact Eventually.of_forall fun w => (b.equivFun.symm_apply_apply _).symm

theorem smooth_jointRead (s : jointCycles P) (i : ι) {z : ℂ}
    (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (C.jointRead M s i) z := by
  obtain ⟨m,b,p,h,he⟩ := s.property
  have hs : s = cycleOf h := Subtype.ext he
  rw [hs]
  exact (((writeJet M h).m.smooth i z hz).prodMk
    (C.chartSmooth ((writeJet M h).B.smooth i z hz))).prodMk
      (C.chartSmooth ((writeJet M h).p.property.2.1 i z hz))

theorem continuous_jointRead (s : jointCycles P) (i : ι) :
    ContinuousOn (C.jointRead M s i) (j.e i).target :=
  fun _ hz => (C.smooth_jointRead M s i hz).continuousAt.continuousWithinAt

omit [FiniteDimensional ℂ Z] in
theorem jointRead_defect (s t : jointCycles P) (c : ℂ) (i : ι) (z : ℂ) :
    C.jointRead M (c • s - t) i z = c • C.jointRead M s i z - C.jointRead M t i z := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change C.τ.symm ((c • s.val.2.1 i z - t.val.2.1 i z) -
      (c * s.val.1 i z - t.val.1 i z) • M.A i z) =
      c • C.τ.symm (s.val.2.1 i z - s.val.1 i z • M.A i z) -
        C.τ.symm (t.val.2.1 i z - t.val.1 i z • M.A i z)
    rw [sub_smul, mul_smul, ← map_smul, ← map_sub, smul_sub]
    congr 1
    abel
  · change C.τ.symm (c • s.val.2.2 i z - t.val.2.2 i z) =
      c • C.τ.symm (s.val.2.2 i z) - C.τ.symm (t.val.2.2 i z)
    rw [map_sub,map_smul]

private theorem jointRow {V : Set ℂ} [CompactSpace V] (i : ι)
    (hw : V ⊆ (j.e i).target) (p : (ℂ × Z) × Z →L[ℂ] ℂ)
    (d : List ℂ) (μ : Measure V) [IsFiniteMeasure μ] :
    ∃ R : jointCycles P →ₗ[ℂ] Lp ℂ 2 μ, ∀ s,
      ∀ᵐ z : V ∂μ, R s z = spatial d (fun w => p (C.jointRead M s i w)) z.val := by
  let a := fun (s : jointCycles P) (w : ℂ) => p (C.jointRead M s i w)
  have hp : ContDiff ℝ ∞ p := p.contDiff.restrict_scalars ℝ
  have ha (s : jointCycles P) (w : ℂ) (h : w ∈ (j.e i).target) :
      ContDiffAt ℝ ∞ (a s) w :=
    hp.contDiffAt.comp w (C.smooth_jointRead M s i h)
  have hd (s : jointCycles P) (z : V) :
      ∀ᶠ w in 𝓝 z.val, ContDiffAt ℝ ∞ (a s) w :=
    ((j.e i).open_target.eventually_mem (hw z.property)).mono (ha s)
  let R (s : jointCycles P) : ContinuousMap V ℂ :=
    ⟨fun z => spatial d (a s) z.val, continuous_iff_continuousAt.mpr fun z =>
      (spatial_smooth (ha s _ (hw z.property)) d).continuousAt.comp
        continuous_subtype_val.continuousAt⟩
  have hdef (s t : jointCycles P) (c : ℂ) : R (c • s - t) = c • R s - R t := by
    ext z
    have he : a (c • s - t) =ᶠ[𝓝 z.val] fun w => c • a s w - a t w := by
      apply Eventually.of_forall
      intro w
      dsimp only [a]
      rw [C.jointRead_defect,map_sub,map_smul]
    exact (spatial_congr he d).trans (spatial_defect (hd s z) (hd t z) d c)
  have h0 : R 0 = 0 := by simpa using hdef 0 0 1
  have hsub (s t : jointCycles P) : R (s - t) = R s - R t := by
    simpa using hdef s t 1
  let Rl : jointCycles P →ₗ[ℂ] ContinuousMap V ℂ :=
    { toFun := R
      map_add' := by
        intro s t
        exact sub_eq_iff_eq_add.mp (by rw [← hsub,add_sub_cancel_right])
      map_smul' := by
        intro c s
        simpa [h0] using hdef s 0 c }
  exact ⟨(ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp Rl,
    fun s => ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (R s)⟩

/-- Simultaneous measurement of all scalar components and all directional
derivatives through order n on the chosen compact chart subsets. -/
theorem jointReading {α : Type*} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ) :
    ∃ R : jointCycles P →ₗ[ℂ] FullArray Z μ n, ∀ s,
      FullRows i (R s) (C.jointRead M s) := by
  choose R hR using fun (a : α × Component Z) (r : Index n) =>
    C.jointRow M (i a.1) (hw a.1) (projection Z a.2) (dirs r) (μ a.1)
  refine ⟨{ toFun := fun s => WithLp.toLp 2 (fun a => WithLp.toLp 2 (fun r => R a r s))
            map_add' := ?_
            map_smul' := ?_ },fun s a r => hR a r s⟩
  · intro s t
    ext1 a
    ext1 r
    exact map_add (R a r) s t
  · intro c s
    ext1 a
    ext1 r
    exact map_smul (R a r) c s

/-- Restrict the joint measurement to the subspace satisfying the
semiharmonic gauge equation. -/
def semiRead (s : semiharmonicTriples P) : ι → ℂ → (ℂ × Z) × Z :=
  C.jointRead M (fromSemiharmonic P s)

omit [FiniteDimensional ℂ Z] in
theorem jointRead_semi (s : semiharmonicTriples P) :
    C.jointRead M (fromSemiharmonic P s) = C.semiRead M s := rfl

theorem smooth_semiRead (s : semiharmonicTriples P) (i : ι) {z : ℂ}
    (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (C.semiRead M s i) z :=
  C.smooth_jointRead M (fromSemiharmonic P s) i hz

theorem continuous_semiRead (s : semiharmonicTriples P) (i : ι) :
    ContinuousOn (C.semiRead M s i) (j.e i).target :=
  C.continuous_jointRead M (fromSemiharmonic P s) i

omit [FiniteDimensional ℂ Z] in
theorem semiRead_defect (s t : semiharmonicTriples P) (c : ℂ) (i : ι) (z : ℂ) :
    C.semiRead M (c • s - t) i z = c • C.semiRead M s i z - C.semiRead M t i z :=
  C.jointRead_defect M (fromSemiharmonic P s) (fromSemiharmonic P t) c i z

theorem semiReading {α : Type*} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ) :
    ∃ R : semiharmonicTriples P →ₗ[ℂ] FullArray Z μ n, ∀ s,
      FullRows i (R s) (C.semiRead M s) := by
  obtain ⟨R,hR⟩ := C.jointReading M i hw μ n
  exact ⟨R.comp (fromSemiharmonic P), fun s => hR (fromSemiharmonic P s)⟩

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
