import ComplexFiberBundle.Geometry.HodgeVariation.DiskTransitionDerivative

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ σ : Type} {Λ : Type*} {D : CurveDisks X ι}
  {c : κ → ι} {U : κ → Set X} {V : Λ → Set X}

/-- A single finite disk system subordinate to both families. Its charts
are obtained by affine changes of the central charts of the target. -/
structure DiskRefinement (D : CurveDisks X ι) (c : κ → ι)
    (U : κ → Set X) (V : Λ → Set X) (σ : Type) where
  disks : CurveDisks X σ
  index : σ → κ
  source : σ → Λ
  center : σ → ℂ
  scale : σ → ℂ
  ne : ∀ i, scale i ≠ 0
  sub : ∀ i, (disks.d i).core 2 ⊆ U (index i) ∩ V (source i)
  chart_eq : ∀ i, disks.e i = (D.e (c (index i))).transHomeomorph
    ((Homeomorph.subRight (center i)).trans (Homeomorph.mulRight₀ (scale i)⁻¹ (inv_ne_zero (ne i))))

namespace DiskRefinement

variable (F : DiskRefinement D c U V σ)

def φ (i : σ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.subRight (F.center i)).trans
    (Homeomorph.mulRight₀ (F.scale i)⁻¹ (inv_ne_zero (F.ne i)))

theorem φ_apply (i : σ) (z : ℂ) : F.φ i z = (z - F.center i) * (F.scale i)⁻¹ := rfl

theorem φ_symm_apply (i : σ) (z : ℂ) :
    (F.φ i).symm z = z * F.scale i + F.center i := by
  change z * ((F.scale i)⁻¹)⁻¹ + F.center i = _
  rw [inv_inv]

theorem chart (i : σ) :
    F.disks.e i = (D.e (c (F.index i))).transHomeomorph (F.φ i) := F.chart_eq i

theorem chart_apply (i : σ) (x : X) :
    F.disks.e i x = F.φ i (D.e (c (F.index i)) x) := by rw [F.chart]; rfl

theorem chart_symm (i : σ) (z : ℂ) :
    (F.disks.e i).symm z = (D.e (c (F.index i))).symm ((F.φ i).symm z) := by
  rw [F.chart]
  rfl

def rebase {B : Type*} (R₀ : κ → κ → B × ℂ → ℂ) (i j : σ) (p : B × ℂ) :=
  F.φ i (R₀ (F.index i) (F.index j) (p.1,(F.φ j).symm p.2))

theorem core_mem {i : σ} {r : ℝ} (hr : r ≤ 2) {x : X}
    (hx : x ∈ (F.disks.d i).core r) :
    x ∈ U (F.index i) ∩ V (F.source i) :=
  F.sub i ⟨hx.1,closedBall_subset_closedBall hr hx.2⟩

theorem overlap_mem {i j : σ} {z : ℂ} (hz : z ∈ F.disks.overlap i j) :
    (F.disks.e i).symm z ∈ U (F.index i) ∩ V (F.source i) ∧
    (F.disks.e i).symm z ∈ U (F.index j) ∩ V (F.source j) := by
  have ht := F.disks.domain i hz.1
  refine ⟨F.core_mem (by norm_num : (1:ℝ) ≤ 2) ⟨(F.disks.e i).map_target ht,?_⟩,
    F.core_mem (by norm_num : (3:ℝ)/4 ≤ 2) hz.2⟩
  change F.disks.e i ((F.disks.e i).symm z) ∈ Disk
  rw [(F.disks.e i).right_inv ht]
  exact hz.1

private theorem shrink (a : LargeCoordinate X) {x : X} (hx : x ∈ a.e.source)
    {O : Set X} (hO : IsOpen O) (ho : x ∈ O) :
    ∃ (b : LargeCoordinate X) (r : ℂ) (hr : r ≠ 0),
      x ∈ b.inner (1/4) ∧ b.core 2 ⊆ O ∧ b.e = a.e.transHomeomorph
        ((Homeomorph.subRight (a.e x)).trans (Homeomorph.mulRight₀ r⁻¹ (inv_ne_zero hr))) := by
  have ho' : O ∈ 𝓝 (a.e.symm (a.e x)) := by
    rw [a.e.left_inv hx]
    exact hO.mem_nhds ho
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (a.e.open_target.mem_nhds (a.e.map_source hx))
      ((a.e.continuousAt_symm (a.e.map_source hx)).preimage_mem_nhds ho'))
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let ψ := (Homeomorph.subRight (a.e x)).trans (Homeomorph.mulRight₀ (r:ℂ)⁻¹ (inv_ne_zero hn))
  let e := a.e.transHomeomorph ψ
  have hf (z : ℂ) : ψ.symm z = z * (r:ℂ) + a.e x := by
    change z * ((r:ℂ)⁻¹)⁻¹ + a.e x = _
    rw [inv_inv]
  have inside (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 2) :
      ψ.symm z ∈ a.e.target ∩ a.e.symm ⁻¹' O := by
    rw [hf]
    apply hsub
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) hr.le).trans
      (by unfold r; linarith)
  have hl : closedBall (0:ℂ) 2 ⊆ e.target := fun z hz => (inside z hz).1
  have fw (y : X) (hy : y ∈ e.source) :
      AnalyticAt ℂ (e ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
    ((a.forward y hy).sub analyticAt_const).mul analyticAt_const
  have bw (y : X) (hy : y ∈ e.source) :
      AnalyticAt ℂ (chartAt ℂ y ∘ e.symm) (e y) := by
    have ht : AnalyticAt ℂ ψ.symm (e y) := by
      rw [show ⇑ψ.symm = (fun z => z * (r:ℂ) + a.e x) from funext hf]
      exact (analyticAt_id.mul analyticAt_const).add analyticAt_const
    have hg := a.inverse y hy
    rw [show a.e y = ψ.symm (e y) from (ψ.symm_apply_apply (a.e y)).symm] at hg
    exact hg.comp ht
  refine ⟨⟨e,hl,fw,bw⟩,r,hn,⟨hx,?_⟩,?_,rfl⟩
  · change (a.e x - a.e x) * (r:ℂ)⁻¹ ∈ ball 0 (1/4)
    simp
  · intro y hy
    have hm : e.symm (e y) ∈ O := (inside (e y) hy.2).2
    rwa [e.left_inv hy.1] at hm

/-- Every pair of open covers, with the first subordinate to the chosen
coordinate charts, has a finite refinement by coordinate disks with room
to spare around their closed unit disks. -/
theorem exists_refinement [CompactSpace X] (D : CurveDisks X ι)
    (c : κ → ι) (U : κ → Set X) (V : Λ → Set X)
    (ho : ∀ i, IsOpen (U i)) (hi : ∀ i, U i ⊆ (D.e (c i)).source)
    (hu : ∀ x, ∃ i, x ∈ U i) (hp : ∀ j, IsOpen (V j)) (hv : ∀ x, ∃ j, x ∈ V j) :
    ∃ n, Nonempty (DiskRefinement D c U V (Fin n)) := by
  classical
  choose i h₁ using hu
  choose j h₂ using hv
  choose d r hr hd hs he using fun x => shrink (D.d (c (i x))) (hi (i x) (h₁ x))
    ((ho (i x)).inter (hp (j x))) ⟨h₁ x,h₂ x⟩
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover (fun x => (d x).inner (1/4))
    (fun x => (d x).open_inner _) (fun x _ => mem_iUnion.mpr ⟨x,hd x⟩)
  let p := Fintype.equivFin ↥s
  let a := fun k => (p.symm k).val
  have cover (x : X) : ∃ k, x ∈ (d (a k)).inner (1/4) := by
    obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
    exact ⟨p ⟨y,hy⟩,by simpa [a] using hx⟩
  exact ⟨_,⟨⟨⟨d ∘ a,cover⟩,i ∘ a,j ∘ a,fun k => D.e (c (i (a k))) (a k),
    r ∘ a,fun k => hr (a k),fun k => hs (a k),fun k => he (a k)⟩⟩⟩

end DiskRefinement
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
