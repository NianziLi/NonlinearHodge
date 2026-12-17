import ComplexFiberBundle.Geometry.HodgeVariation.LocalSquareDecay
import ComplexFiberBundle.Geometry.HodgeVariation.FullDiskComponents
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
set_option maxHeartbeats 2400000

variable {Z ι α : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}

theorem measured_entry_limit (i : α → ι) (hm : ∀ a, DiskArea (μ a))
    {x : ℕ → FullArray Z μ n} {y : FullArray Z μ n}
    {f : ℕ → ι → ℂ → (ℂ × Z) × Z} {g : ι → ℂ → (ℂ × Z) × Z}
    (h : Tendsto x atTop (𝓝 y)) (hx : ∀ r, FullRows i (x r) (f r)) (hy : FullRows i y g)
    (a : α) (l : Component Z) :
    Tendsto (fun r => lpNorm (fun z => projection Z l (f r (i a) z - g (i a) z))
      2 (volume.restrict (W a))) atTop (𝓝 0) := by
  let t : Index n := ⟨0,fun _ => false⟩
  let p := fun w : FullArray Z μ n => w (a,l) t
  have hp : Continuous p := (PiLp.continuous_apply 2 _ t).comp (PiLp.continuous_apply 2 _ (a,l))
  have ha : Tendsto (fun n => p (x n)) atTop (𝓝 (p y)) := hp.continuousAt.tendsto.comp h
  have ht := (ha.sub (tendsto_const_nhds (x := p y))).norm
  rw [sub_self,norm_zero] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  have hs : MeasurableSet (W a) := by
    obtain ⟨u,r,_,he⟩ := (hm a).1
    rw [he]
    exact Metric.isClosed_closedBall.measurableSet
  let F := fun z => projection Z l (f r (i a) z - g (i a) z)
  have he : ⇑(p (x r) - p y) =ᵐ[μ a] F ∘ (Subtype.val : W a → ℂ) := by
    filter_upwards [Lp.coeFn_sub (p (x r)) (p y),hx r (a,l) t,hy (a,l) t] with z hz hz₁ hz₂
    rw [hz]
    change p (x r) z - p y z = projection Z l (_ - _)
    rw [map_sub]
    exact congrArg₂ (· - ·) hz₁ hz₂
  have hmap : Measure.map (Subtype.val : W a → ℂ) (μ a) = volume.restrict (W a) := by
    rw [(hm a).2]
    exact map_comap_subtype_coe hs _
  change ‖p (x r) - p y‖ = lpNorm F 2 (volume.restrict (W a))
  rw [Lp.norm_def,← toReal_eLpNorm,eLpNorm_congr_ae he,← hmap,
    (MeasurableEmbedding.subtype_coe hs).eLpNorm_map_measure]

theorem measured_decay (i : α → ι) (hm : ∀ a, DiskArea (μ a))
    {x : ℕ → FullArray Z μ n} {y : FullArray Z μ n}
    {f : ℕ → ι → ℂ → (ℂ × Z) × Z} {g : ι → ℂ → (ℂ × Z) × Z}
    (h : Tendsto x atTop (𝓝 y)) (hx : ∀ r, FullRows i (x r) (f r)) (hy : FullRows i y g)
    (a : α) (hc : ∀ r, ContinuousOn (f r (i a)) (W a)) (hc' : ContinuousOn (g (i a)) (W a))
    (l : (ℂ × Z) × Z →ₗ[ℂ] ℂ) :
    Vanishing (W a) (fun r z => l (f r (i a) z - g (i a) z)) := by
  have hK : IsCompact (W a) := by
    obtain ⟨u,r,_,he⟩ := (hm a).1
    rw [he]
    exact isCompact_closedBall _ _
  let e := Module.finBasis ℂ ((ℂ × Z) × Z)
  let v := fun b r z => projection Z b (f r (i a) z - g (i a) z)
  have hv (b) : Vanishing (W a) (v b) :=
    ⟨fun r => (projection Z b).continuous.comp_continuousOn ((hc r).sub hc'),
      measured_entry_limit i hm h hx hy a b⟩
  have hs := Vanishing.sum hK (fun b => (hv b).mul hK (continuousOn_const (c := l (e b))))
  apply hs.congr hK
  intro r z _
  have he := congrArg l (e.sum_repr (f r (i a) z - g (i a) z))
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact he

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
