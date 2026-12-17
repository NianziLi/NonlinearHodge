import ComplexFiberBundle.Geometry.HodgeVariation.LpBracket
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open Set Filter LieAlgebra MeasureTheory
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
    {j : CurveAtlas X ι} {J : AdjointFrames j L}

open LinearizedHodge RotateSemiharmonicLift.HiggsData

open StrongLimit

/-- Null sets pull back across a change of holomorphic charts. Only the
inverse coordinate map needs to be differentiated. -/
theorem transition_ae (j : CurveAtlas X ι) (i k : ι)
    {U V : Set ℂ} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hi : U ⊆ ((j.e i).symm.trans (j.e k)).source)
    (hk : MapsTo ((j.e i).symm.trans (j.e k)) U V)
    {p : ℂ → Prop} (h : ∀ᵐ z ∂(volume.restrict V), p z) :
    ∀ᵐ z ∂(volume.restrict U), p (((j.e i).symm.trans (j.e k)) z) := by
  let e := (j.e i).symm.trans (j.e k)
  rw [ae_restrict_iff' hV,ae_iff] at h
  rw [ae_restrict_iff' hU,ae_iff]
  let S := e.target ∩ {z | ¬ (z ∈ V → p z)}
  have hs : volume S = 0 := measure_mono_null inter_subset_right h
  have hd : DifferentiableOn ℝ e.symm S := by
    intro z hz
    have hg := j.compatible k i ((j.e k).symm z) ((j.e k).map_target hz.1.1) hz.1.2
    rw [(j.e k).right_inv hz.1.1] at hg
    exact (hg.restrictScalars ℝ).differentiableWithinAt
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hs)
  intro z hz
  have hn : z ∈ U ∧ ¬p (e z) := Classical.not_imp.mp hz
  exact ⟨e z,⟨e.map_source (hi hn.1),fun hm => hn.2 (hm (hk hn.1))⟩, e.left_inv (hi hn.1)⟩

/-- Local coordinate limits of the same smooth sections agree on every
overlap where both compact sets contain a neighborhood of the point. -/
theorem lp_transition (J : AdjointFrames j L) (s : ℕ → Sec J) (i k : ι)
    (U V : Set ℂ) (hU : IsCompact U) (hV : IsCompact V)
    (hi : U ⊆ (j.e i).target) (hk : V ⊆ (j.e k).target) (f g : ℂ → L)
    (hf : ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (f z)) U)
    (hg : ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (g z)) V)
    (hc : ∀ l, Tendsto (fun m => lpNorm (fun z =>
      (Module.finBasis ℂ L).coord l ((s m).val i z - f z)) 2 (volume.restrict U)) atTop (𝓝 0))
    (hd : ∀ l, Tendsto (fun m => lpNorm (fun z =>
      (Module.finBasis ℂ L).coord l ((s m).val k z - g z)) 2 (volume.restrict V)) atTop (𝓝 0))
    (x : X) (hx : x ∈ (j.e i).source) (hy : x ∈ (j.e k).source)
    (ha : j.e i x ∈ interior U) (hb : j.e k x ∈ interior V) :
    f (j.e i x) = J.g i k x (g (j.e k x)) := by
  let e := (j.e i).symm.trans (j.e k)
  let W := interior U ∩ (e.source ∩ e ⁻¹' interior V)
  have ho : IsOpen W := isOpen_interior.inter (e.isOpen_inter_preimage isOpen_interior)
  have hiW : W ⊆ U := fun _ hz => interior_subset hz.1
  have hkW : MapsTo e W V := fun _ hz => interior_subset hz.2.2
  have hxW : j.e i x ∈ W := by
    refine ⟨ha,⟨(j.e i).map_source hx,?_⟩,?_⟩
    · change (j.e i).symm (j.e i x) ∈ (j.e k).source
      rwa [(j.e i).left_inv hx]
    · change j.e k ((j.e i).symm (j.e i x)) ∈ interior V
      rwa [(j.e i).left_inv hx]
  obtain ⟨p,hp,ht⟩ := lp_seq hU (fun m => (s m).val i) f
    (fun m l z hz => ((s m).property.2.1 i z (hi hz) l).continuousAt.continuousWithinAt)
    hf hc
  obtain ⟨q,hq,ht'⟩ := lp_seq hV (fun m => (s (p m)).val k) g
    (fun m l z hz => ((s (p m)).property.2.1 k z (hk hz) l).continuousAt.continuousWithinAt)
    hg (fun l => (hd l).comp hp.tendsto_atTop)
  have htW := ae_restrict_of_ae_restrict_of_subset hiW ht
  have htW' := transition_ae j i k ho.measurableSet hV.measurableSet
    (fun _ hz => hz.2.1) hkW ht'
  let T := fun z => J.g i k ((j.e i).symm z)
  have eq (l : L →ₗ[ℂ] ℂ) :
      (fun z => l (f z)) =ᵐ[volume.restrict W] fun z => l (T z (g (e z))) := by
    filter_upwards [htW,htW',ae_restrict_mem ho.measurableSet] with z hz hw hzW
    let m := l.comp (T z).toLinearMap
    refine tendsto_nhds_unique ((hz l).comp hq.tendsto_atTop)
      ((hw m).congr ?_)
    intro a
    have he := (s (p (q a))).property.2.2 i k ((j.e i).symm z)
      ((j.e i).map_target hzW.2.1.1) hzW.2.1.2
    rw [(j.e i).right_inv hzW.2.1.1,one_smul] at he
    exact congrArg l he.symm
  have cont (l : L →ₗ[ℂ] ℂ) : ContinuousOn (fun z => l (T z (g (e z)))) W := by
    let m := fun z => l.comp (T z).toLinearMap
    change ContinuousOn (fun z => m z (g (e z))) W
    rw [show (fun z => m z (g (e z))) = _ from funext fun z => coord_sum (m z) (g (e z))]
    apply continuousOn_finsetSum
    intro r _
    have hc' : ContinuousOn e W := e.continuousOn.mono (fun _ hz => hz.2.1)
    apply ((hg ((Module.finBasis ℂ L).coord r)).comp hc' hkW).mul
    intro z hz
    have hh := J.hol i k ((j.e i).symm z) ((j.e i).map_target hz.2.1.1)
      hz.2.1.2 (Module.finBasis ℂ L r) l
    rw [(j.e i).right_inv hz.2.1.1] at hh
    exact hh.continuousAt.continuousWithinAt
  apply ext_coord
  intro l
  let m := (Module.finBasis ℂ L).coord l
  have h := Measure.eqOn_open_of_ae_eq (eq m) ho ((hf m).mono hiW) (cont m) hxW
  change m (f (j.e i x)) =
    m (J.g i k ((j.e i).symm (j.e i x)) (g (j.e k ((j.e i).symm (j.e i x))))) at h
  rw [(j.e i).left_inv hx] at h
  exact h

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
