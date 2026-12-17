import ComplexFiberBundle.Geometry.HodgeVariation.MarkedFiberLeviChange
noncomputable section

open Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
    {x : D.total.carrier}
    {M N W V : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace CharacterChart

variable {k : CharacterChart D M W} {l : CharacterChart D N V}
    {r s : NativeReconstruction D x}

theorem Change.read (c : k.Change l) (hr : k.Reads r) : l.Reads r where
  stationary μ := by erw [c.tangent,hr.stationary,map_zero]
  rotation v := by
    have h := c.complex.self_of_nhds (k.rate v.val)
    rw [c.zero] at h
    erw [c.tangent,c.tangent,hr.rotation,h]
  metric v w := by
    erw [c.tangent,c.tangent,hr.metric,c.form]

theorem Reads.vertical_injective (hr : k.Reads r) (h : r.Laws)
    (v w : NativeVertical D x) (eq : k.rate v.val = k.rate w.val) : v = w := by
  apply sub_eq_zero.mp
  by_contra hn
  have h0 : k.rate (v-w).val = 0 := by erw [Submodule.coe_sub,map_sub,eq,sub_self]
  have hp := h.tangent.positive _ hn
  erw [hr.metric,h0,form,show ((0 : M),(0 : W)) = 0 from rfl,map_zero,zero_apply] at hp
  exact lt_irrefl _ hp

theorem Reads.unique (hr : k.Reads r) (hs : k.Reads s) (h : r.Laws) (h' : s.Laws) :
    r = s := by
  have hg : r.gm = s.gm := by
    apply Subtype.ext
    apply LinearMap.ext
    intro μ
    have hv : (show NativeVertical D x from Splittings.difference s.gm r.gm μ) = 0 := by
      apply hr.vertical_injective h
      change k.rate (r.gm.val μ - s.gm.val μ) = k.rate 0
      erw [map_sub,hr.stationary,hs.stationary,map_zero,sub_zero]
    exact sub_eq_zero.mp (congrArg Subtype.val hv)
  have hspl : r.symplectic = s.symplectic := by
    apply Subtype.ext
    apply LinearMap.ext
    intro μ
    erw [h.symplectic_apply,h'.symplectic_apply,hg]
  have ha : r.A = s.A := by
    apply LinearMap.ext
    intro v
    exact hr.vertical_injective h _ _ ((hr.rotation v).trans (hs.rotation v).symm)
  have hb : r.B = s.B :=
    LinearMap.ext fun v => (h.dolbeault v).trans (h'.dolbeault v).symm
  have hm : r.metric = s.metric := by
    funext v w
    rw [hr.metric,hs.metric,ha]
  cases r
  cases s
  congr

/-- Compatibility on a marking overlap. Neither metric equality nor
agreement of the horizontal lifts is assumed. -/
theorem Change.agree (c : k.Change l) (hr : k.Reads r) (hs : l.Reads s)
    (h : r.Laws) (h' : s.Laws) : r = s :=
  (c.read hr).unique hs h h'

end CharacterChart
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
end