import ComplexFiberBundle.Geometry.HodgeVariation.AdjointLiftOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointLiftJets
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalAdjointFrames

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

open ComplexSemisimple
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ κ₀ η Z : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
  [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

variable (V : FramedAtlas A j H u) (pr : Principal A D H)
    (hg : ComplexSemisimple H e)
    {a : ℕ → κ → ℂ → G} {B : κ → ℂ → Op Z}

def gaugeTransition (i k : κ) (x : S) : G := V.ratio pr i (V.sectionAt k x)

structure AdjointLiftData (e : η) (a : ℕ → κ → ℂ → G) (B : κ → ℂ → Op Z) : Prop where
  localData : ∀ i, GaugeLimit H e (fun n => a n i) (B i) (j.e i).target
  overlap : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    GaugeLimit.Overlap (fun n => a n i) (fun n => a n k) (j.e i x) (j.e k x)
      (V.gaugeTransition pr i k x)

variable {V pr}

omit [FiniteDimensional ℂ Z] [IsTopologicalGroup G] in
theorem gaugeTransition_continuous (V : FramedAtlas A j H u) (pr : Principal A D H)
    (i k : κ) {x : S} (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    ContinuousAt (V.gaugeTransition pr i k) x := by
  have ht := ((V.ratio_hol pr i k x hi hk).1.comp ((j.e i).continuousAt hi))
  apply ht.congr_of_eventuallyEq
  filter_upwards [(j.e i).open_source.mem_nhds hi] with y hy
  simp only [gaugeTransition,Function.comp_apply,(j.e i).left_inv hy]

namespace AdjointLiftData
variable (L : V.AdjointLiftData pr e a B) (K : LiftChart H e)
    {k : ℕ} {W : Fin k → Set ℂ} (I : Fin k → κ) (σ : S → Fin k)

def patchLift (V : FramedAtlas A j H u) (pr : Principal A D H)
    (K : LiftChart H e) (a : ℕ → κ → ℂ → G) (B : κ → ℂ → Op Z)
    (I : Fin k → κ) (σ : S → Fin k) (n : ℕ) (i : κ) (z : ℂ) : G :=
  let x := (j.e i).symm z
  let m := I (σ x)
  let T := V.gaugeTransition pr i m x
  T * K.corrected (a n m (j.e m x)) (B m (j.e m x)) * T⁻¹

omit [FiniteDimensional ℂ Z] [IsTopologicalGroup G] in
theorem patchLift_glue (V : FramedAtlas A j H u) (pr : Principal A D H)
    (a : ℕ → κ → ℂ → G) (B : κ → ℂ → Op Z)
    (hs : ∀ x, x ∈ (j.e (I (σ x))).source) (n : ℕ) (i m : κ) {x : S}
    (hi : x ∈ (j.e i).source) (hm : x ∈ (j.e m).source) :
    patchLift V pr K a B I σ n i (j.e i x) = V.gaugeTransition pr i m x *
      patchLift V pr K a B I σ n m (j.e m x) * (V.gaugeTransition pr i m x)⁻¹ := by
  have he : V.gaugeTransition pr i m x * V.gaugeTransition pr m (I (σ x)) x =
      V.gaugeTransition pr i (I (σ x)) x :=
    V.ratio_cocycle pr _ _ _ _ hm (hs x)
  simp only [patchLift,(j.e i).left_inv hi,(j.e m).left_inv hm]
  rw [← he]
  group

include hg L
theorem patchLift_agrees [T2Space S] [∀ r, CompactSpace (W r)]
    (hw : ∀ r, W r ⊆ (j.e (I r)).target)
    (hs : ∀ x, x ∈ (j.e (I (σ x))).source ∧ j.e (I (σ x)) x ∈ W (σ x))
    (i : κ) {z : ℂ} (hz : z ∈ (j.e i).target) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      patchLift V pr K a B I σ p.1 i p.2 = K.corrected (a p.1 i p.2) (B i p.2) := by
  let x := (j.e i).symm z
  have hi : x ∈ (j.e i).source := (j.e i).map_target hz
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  let X := fun p : ℕ × ℂ => (j.e i).symm p.2
  have hx : Tendsto X l (𝓝 x) := ((j.e i).continuousAt_symm hz).tendsto.comp tendsto_snd
  have he (r : Fin k) : ∀ᶠ p : ℕ × ℂ in l, σ (X p) = r →
      patchLift V pr K a B I σ p.1 i p.2 = K.corrected (a p.1 i p.2) (B i p.2) := by
    by_cases hm : x ∈ (j.e (I r)).source
    · have hv := ((j.e (I r)).continuousAt hm).tendsto.comp hx
      have hr := (V.gaugeTransition_continuous pr i (I r) hi hm).tendsto.comp hx
      have ho := L.overlap i (I r) x hi hm
      rw [show j.e i x = z from (j.e i).right_inv hz] at ho
      have ht : ∀ᶠ p in l, GaugeLimit.Overlap (fun n => a n i) (fun n => a n (I r))
          p.2 (j.e (I r) (X p)) (V.gaugeTransition pr i (I r) (X p)) := by
        filter_upwards [hx ((j.e i).open_source.mem_nhds hi),
          hx ((j.e (I r)).open_source.mem_nhds hm),tendsto_snd.eventually
            (show ∀ᶠ y in 𝓝 z, y ∈ (j.e i).target from (j.e i).open_target.mem_nhds hz)]
          with p hp hq hp'
        have h := L.overlap i (I r) (X p) hp hq
        rwa [show j.e i (X p) = p.2 from (j.e i).right_inv hp'] at h
      have h₁ := (L.localData i).overlap_corrected hg (L.localData (I r)) K hz
        ((j.e (I r)).map_source hm) ho tendsto_fst tendsto_snd hv hr ht
      filter_upwards [h₁] with p hp heq
      unfold patchLift
      simp only [X] at heq
      simp only [heq]
      exact hp.symm
    · let Y := (j.e (I r)).symm '' W r
      have hc : IsCompact Y := (isCompact_iff_compactSpace.mpr (inferInstance :
        CompactSpace (W r))).image_of_continuousOn
          ((j.e (I r)).continuousOn_symm.mono (hw r))
      have hy : x ∉ Y := by
        rintro ⟨y,hy,hx'⟩
        exact hm (hx' ▸ (j.e (I r)).map_target (hw r hy))
      filter_upwards [hx (hc.isClosed.isOpen_compl.mem_nhds hy)] with p hp heq
      obtain ⟨hp',hp''⟩ := hs (X p)
      rw [heq] at hp' hp''
      exact (hp ⟨_,hp'',(j.e (I r)).left_inv hp'⟩).elim
  filter_upwards [eventually_all.mpr he] with p hp
  exact hp _ rfl

end AdjointLiftData
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
