import ComplexFiberBundle.Geometry.HodgeVariation.SmoothGaugeBox

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes

set_option maxHeartbeats 2400000

variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T L E ι : Type*} [TopologicalSpace T] {t₀ : T}
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {V : T → Type*} [∀ t, TopologicalSpace (V t)]
    {A : ∀ t, Atlas (V t) E S G ι} {b : T → L}

/-- The group coordinate of the family section at the reference
parameter in the smooth principal patch centered at r. -/
def referenceGauge (h : ∀ t, Principal (A t) D H)
    (σ : S → ∀ p : S × T, V p.2) (t₀ : T) (r i x : S) : G :=
  (patch (h t₀) r).ρ (σ i (x,t₀))

/-- On a slice, the ratio of the two chosen smooth local sections
is smooth even if their individual pointwise coordinates are not. -/
theorem reference_smooth [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    (hg : ComplexSemisimple H e) (h : ∀ t, Principal (A t) D H)
    (F : Family (fun t => ofPrincipal (h t)) t₀) (σ : S → ∀ p : S × T, V p.2)
    (hs : ∀ i p, p ∈ F.U i → (A p.2).π (σ i p) = p.1 ∧
      F.frame i p = (patch (h p.2) p.1).ρ (σ i p))
    (r i x : S) (hr : x ∈ (patch (h t₀) r).V) (hi : (x,t₀) ∈ F.U i) :
    SmoothGroupAt D H (referenceGauge h σ t₀ r i) x := by
  let P := ofPrincipal (h t₀)
  have h₁ := P.smooth r x x hr (P.mem x)
  have h₂ := F.smooth i (x,t₀) hi
  have hc : ContinuousAt (fun y : S => (y,t₀)) x :=
    continuousAt_id.prodMk_nhds continuousAt_const
  apply (SmoothGroupAt.mul hg h₁ h₂).congr
  filter_upwards [(patch (h t₀) r).op.eventually_mem hr,
    hc.eventually ((F.op i).eventually_mem hi)] with y hy hy'
  obtain ⟨hπ,hρ⟩ := hs i (y,t₀) hy'
  change referenceGauge h σ t₀ r i y =
    ((P.frame r y)⁻¹ * P.frame x y) * ((P.frame x y)⁻¹ * F.frame i (y,t₀))
  rw [mul_assoc,mul_inv_cancel_left,hρ]
  exact (patch_coordinate (h t₀) hy (σ i (y,t₀)) hπ).symm

/-- Formula for the product gauge in a fixed smooth patch on the
reference bundle and the actual family section on the target bundle. -/
theorem change_frame (h : ∀ t, Principal (A t) D H)
    (F : Family (fun t => ofPrincipal (h t)) t₀) (σ : S → ∀ p : S × T, V p.2)
    (hs : ∀ i p, p ∈ F.U i → (A p.2).π (σ i p) = p.1 ∧
      F.frame i p = (patch (h p.2) p.1).ρ (σ i p))
    (R : ProductGauge b h F σ) (r i : S) (t : T) (ht : t ∈ R.N) (p : V t₀)
    (hr : (A t₀).π p ∈ (patch (h t₀) r).V) (hi : ((A t₀).π p,t) ∈ F.U i)
    (hi' : ((A t₀).π p,t₀) ∈ F.U i) :
    R.f t ht p = (A t).R (R.c i ((A t₀).π p,t) *
      (referenceGauge h σ t₀ r i ((A t₀).π p))⁻¹ * (patch (h t₀) r).ρ p)
      (σ i ((A t₀).π p,t)) := by
  let x := (A t₀).π p
  let C := patch (h t₀) r
  let s := σ i (x,t₀)
  have hπ : (A t₀).π s = x := (hs i (x,t₀) hi').1
  have hx : (A t₀).R (C.ρ s) (C.σ x) = s := by
    have e := C.trivial s (by rw [hπ]; exact hr)
    rwa [hπ] at e
  have hp : (A t₀).R ((C.ρ s)⁻¹ * C.ρ p) s = p := by
    calc
      _ = (A t₀).R ((C.ρ s)⁻¹ * C.ρ p) ((A t₀).R (C.ρ s) (C.σ x)) :=
        congrArg _ hx.symm
      _ = p := by rw [(h t₀).act,mul_inv_cancel_left]; exact C.trivial p hr
  have he := R.forward i (x,t) ht hi hi' ((C.ρ s)⁻¹ * C.ρ p)
  change R.f t ht ((A t₀).R ((C.ρ s)⁻¹ * C.ρ p) s) =
    (A t).R (R.c i (x,t) * ((C.ρ s)⁻¹ * C.ρ p)) (σ i (x,t)) at he
  rw [hp,← mul_assoc] at he
  exact he

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
