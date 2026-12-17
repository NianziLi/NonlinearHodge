import ComplexFiberBundle.Geometry.HodgeVariation.ActualBundleGauge
import ComplexFiberBundle.Geometry.HodgeVariation.JointCompactGauge

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
set_option maxHeartbeats 2400000
variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

variable {T L E ι : Type*} [TopologicalSpace T] {t₀ : T}
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {V : T → Type*} [∀ t, TopologicalSpace (V t)]
    {A : ∀ t, Atlas (V t) E S G ι}

/-- A genuine product trivialization, linear in each principal torsor.
The coordinate laws are expressed on the actual local sections σ.
Both directions are smooth jointly in the marked base and parameters. -/
structure ProductGauge (b : T → L) (h : ∀ t, Principal (A t) D H)
    (F : Family (fun t => ofPrincipal (h t)) t₀)
    (σ : S → ∀ p : S × T, V p.2) where
  N : Set T
  op : IsOpen N
  mem : t₀ ∈ N
  f : ∀ t ∈ N, V t₀ ≃ₜ V t
  identity : ∀ q, f t₀ mem q = q
  proj : ∀ t ht q, (A t).π (f t ht q) = (A t₀).π q
  equivariant : ∀ t ht q g, f t ht ((A t₀).R g q) = (A t).R g (f t ht q)
  smooth : ∀ t ht, SmoothBundleMap (A t₀) (A t) (f t ht) ∧
    SmoothBundleMap (A t) (A t₀) (f t ht).symm
  cover : ∀ x t, t ∈ N → ∃ i, (x,t) ∈ F.U i ∧ (x,t₀) ∈ F.U i
  c : S → S × T → G
  coefficients : ∀ i p, p.2 ∈ N → p ∈ F.U i → (p.1,t₀) ∈ F.U i →
    JointAt D H b (c i) p ∧ JointAt D H b (fun y => (c i y)⁻¹) p
  forward : ∀ i (p : S × T) (ht : p.2 ∈ N), p ∈ F.U i → (p.1,t₀) ∈ F.U i →
    ∀ g, f p.2 ht ((A t₀).R g (σ i (p.1,t₀))) = (A p.2).R (c i p * g) (σ i p)
  backward : ∀ i (p : S × T) (ht : p.2 ∈ N), p ∈ F.U i → (p.1,t₀) ∈ F.U i →
    ∀ g, (f p.2 ht).symm ((A p.2).R g (σ i p)) = (A t₀).R ((c i p)⁻¹ * g) (σ i (p.1,t₀))

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]

theorem product_gauge (hg : ComplexSemisimple H e) (b : T → L)
    (h : ∀ t, Principal (A t) D H) (F : Family (fun t => ofPrincipal (h t)) t₀)
    (hj : F.JointChanges b) (σ : S → ∀ p : S × T, V p.2)
    (hs : ∀ i p, p ∈ F.U i → (A p.2).π (σ i p) = p.1 ∧
      F.frame i p = (patch (h p.2) p.1).ρ (σ i p)) :
    Nonempty (ProductGauge b h F σ) := by
  obtain ⟨N,v,ho,hm,hh,cover,hv⟩ := F.gauge_on_product hg hj
  choose f hf using fun t ht => actual_gauge hg (h t₀) (h t)
    (fun x => v (x,t)) (hv t ht)
  have base (i : S) (p : S × T) (ht : p.2 ∈ N)
      (hi : p ∈ F.U i) (hi' : (p.1,t₀) ∈ F.U i) :
      f p.2 ht (σ i (p.1,t₀)) = (A p.2).R (F.coord v i p) (σ i p) := by
    obtain ⟨hπ,hρ⟩ := hs i p hi
    obtain ⟨hπ',hρ'⟩ := hs i (p.1,t₀) hi'
    obtain ⟨hp,_,_,_,hc⟩ := hf p.2 ht
    have cp := hc (σ i (p.1,t₀))
    change (A t₀).π (σ i (p.1,t₀)) = p.1 at hπ'
    rw [hπ'] at cp
    apply coord_ext (h p.2) ((hp _).trans hπ') (show
      (A p.2).π ((A p.2).R (F.coord v i p) (σ i p)) = p.1 from
        Eq.trans (((A p.2).fibers (σ i p) _).mpr ⟨_,rfl⟩).symm hπ)
    have eq := frame_ratio (h p.2) (p := σ i p)
      (q := (A p.2).R (F.coord v i p) (σ i p)) (g := F.coord v i p) hπ rfl
    rw [cp,inv_mul_eq_iff_eq_mul.mp eq]
    dsimp only [Family.coord]
    rw [hρ,hρ']
    group
  refine ⟨⟨N,ho,hm,f,?_,fun t ht => (hf t ht).1,fun t ht => (hf t ht).2.1,
    fun t ht => ⟨(hf t ht).2.2.1,(hf t ht).2.2.2.1⟩,cover,F.coord v,?_,?_,?_⟩⟩
  · intro q
    apply coord_ext (h t₀) ((hf t₀ hm).1 q) rfl
    rw [(hf t₀ hm).2.2.2.2 q,hh.1 _ (mem_univ _),one_mul]
  · intro i p ht hi hi'
    have c := hh.2 p (mem_univ _) ht i hi hi'
    exact ⟨c,JointAt.inv hg c⟩
  · intro i p ht hi hi' g
    rw [(hf p.2 ht).2.1,base i p ht hi hi',(h p.2).act]
  · intro i p ht hi hi' g
    apply (f p.2 ht).injective
    rw [(f p.2 ht).apply_symm_apply,(hf p.2 ht).2.1,base i p ht hi hi',
      (h p.2).act,mul_inv_cancel_left]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
