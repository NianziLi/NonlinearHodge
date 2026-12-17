import ComplexFiberBundle.Geometry.HodgeVariation.ModelCenterSections

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (P : Model.{u,v,w} D H)
    (O : FiniteSlices.{l} (ambient hg c P))

/-- Shrinking changes the domains of the auxiliary representatives,
while preserving every plot in the original regular locus. -/
theorem centered_shrink (h : CenterCharts hg c P O N) :
    ∃ R : FiniteSlices.{l} (ambient hg c P), MarkedCharts hg c P N R ∧
      SliceFamilies hg c P R N ∧ marked hg c P R = marked hg c P O := by
  obtain ⟨R,hr,hw,he⟩ := centered_atlas hg c P O h
  refine ⟨R,hr,hw,?_⟩
  unfold marked
  rw [he]

theorem centered_fibration (h : CenterCharts hg c P O N) :
    ChartFibration (marked hg c P O) Sigma.fst N := by
  obtain ⟨R,hr,hw,he⟩ := centered_shrink hg c P O h
  rw [← he]
  exact marked_fibration hg c P R hr hw

theorem centered_inverse (hφ : ComplexBase.Hol M N φ) (h : CenterCharts hg c P O N)
    (T : Parameter) (v : T.Pts → product hg c φ P)
    (hy : marked hg c P O T (fun t => (v t).val.1))
    (hu : M.plots T (fun t => (v t).val.2)) :
    relative hg c φ a P M T ((branchEquiv hg c φ a P).symm ∘ v) := by
  obtain ⟨R,hr,hw,he⟩ := centered_shrink hg c P O h
  rw [← he] at hy
  exact marked_inverse hg c φ a P R hφ hr hw T v hy hu

/-- Bidirectional comparison for the original finite charts, keeping
the base point, representative and branch equivalence unchanged. -/
theorem centered_bihol (hφ : ComplexBase.Hol M N φ) (hs : RelativeCharts hg c φ a P M)
    (h : CenterCharts hg c P O N) :
    let j := branchEquiv hg c φ a P
    ∀ T v, relative hg c φ a P M T v ↔
      M.plots T (fun t => (j (v t)).val.2) ∧
      marked hg c P O T (fun t => (j (v t)).val.1) := by
  obtain ⟨R,hr,hw,he⟩ := centered_shrink hg c P O h
  rw [← he]
  exact branch_bihol hg c φ a P R hφ hs hr hw

theorem centered_forward (hφ : ComplexBase.Hol M N φ) (hs : RelativeCharts hg c φ a P M)
    (h : CenterCharts hg c P O N) (T : Parameter) (v : T.Pts → src hg c φ a P)
    (hv : relative hg c φ a P M T v) :
    marked hg c P O T (fun t => (branchEquiv hg c φ a P (v t)).val.1) :=
  ((centered_bihol hg c φ a P O hφ hs h T v).mp hv).2

/-- Local regularity at the particular original tangent chart supplied
by the construction. Its configuration map, group action and tangent
reading all remain those of the original uniformizer. -/
theorem centered_tangent (h : CenterCharts hg c P O N) (z : dst hg c P)
    (i : O.I) (he : O.label i 0 = forget hg c P z)
    (t : O.CenterTangent i Sigma.fst N) :
    N.plots (O.dom i) (Sigma.fst ∘ O.w i) ∧
    Function.Surjective (fderiv ℂ (O.baseExpression i Sigma.fst N) 0) ∧
    (∃ W ∈ 𝓝 (O.center i), InjOn (O.w i) W) ∧
    RegularPoint (Saturated O.maps) (O.label i 0) := by
  have hp := marked_base hg c P O h i
  have hc : z.2.val ∈ coveredAt hg c P O z.1 := ⟨i,O.center i,he⟩
  have hgood := (fixed_regular hg c P O h.fixed z.1 hc).mp z.2.property
  refine ⟨hp,t.regular O i h.overlap hp (Sigma.mk z.1) (object_inj hg c P z.1)
    ?_ he.symm hgood⟩
  rw [he]
  exact object_range hg c P z.1

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
end
