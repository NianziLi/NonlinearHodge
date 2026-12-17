import ComplexFiberBundle.Topology.Surfaces.SurfaceTileBoundary

noncomputable section
open Filter Set Metric
open scoped Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000

namespace Tile

private def shear (g : ℝ → ℝ) (hg : Continuous g) : ℂ ≃ₜ ℂ where
  toFun z := z - (g z.re : ℂ) * Complex.I
  invFun z := z + (g z.re : ℂ) * Complex.I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_id.sub
    ((Complex.continuous_ofReal.comp (hg.comp Complex.continuous_re)).mul continuous_const)
  continuous_invFun := continuous_id.add
    ((Complex.continuous_ofReal.comp (hg.comp Complex.continuous_re)).mul continuous_const)

private lemma interpolate {a b u : ℝ} (hab : a < b) (hu : u ∈ Ioo (0:ℝ) 1) :
    a + u * (b - a) ∈ Ioo a b :=
  ⟨lt_add_of_pos_right _ (mul_pos hu.1 (sub_pos.mpr hab)),
    by linarith only [mul_lt_of_lt_one_left (sub_pos.mpr hab) hu.2]⟩

variable {p : Tile} {c : ℂ} {r : ℝ} {K : Set ℂ}

private lemma extend_bounds (h : p.Adapted c r K) :
    ∃ l u : ℝ → ℝ, Continuous l ∧ Continuous u ∧
      ∀ t ∈ Icc p.left p.right, l t = p.low t ∧ u t = p.high t := by
  let proj := fun t => (Set.projIcc p.left p.right h.lt.le t).val
  have hc : Continuous proj := continuous_subtype_val.comp continuous_projIcc
  have hm (t : ℝ) : proj t ∈ Icc p.left p.right := (Set.projIcc _ _ h.lt.le t).property
  refine ⟨p.low ∘ proj,p.high ∘ proj,h.lo.comp_continuous hc hm,h.hi.comp_continuous hc hm,?_⟩
  intro t ht
  simp [proj,Set.projIcc_of_mem h.lt.le ht]

/-- At any interior point of a genuine side, the exterior is locally
a half-plane after a homeomorphism of the coordinate plane. -/
theorem Adapted.flatten (h : p.Adapted c r K) {i : Fin 4} (hi : i ∈ p.sides)
    {z : ℂ} (hz : z ∈ p.side i '' Ioo 0 1) :
    ∃ (e : ℂ ≃ₜ ℂ) (H : Set ℂ), Convex ℝ H ∧
      ∀ᶠ w in 𝓝 z, w ∉ p.region ↔ e w ∈ H := by
  obtain ⟨l,u,hl,hu,he⟩ := extend_bounds h
  have hmem {w : ℂ} (hw : w.re ∈ Icc p.left p.right) :
      w ∈ p.region ↔ l w.re ≤ w.im ∧ w.im ≤ u w.re := by
    change w.re ∈ Icc p.left p.right ∧ _ ↔ _
    rw [(he _ hw).1,(he _ hw).2,and_iff_right hw]
    rfl
  have hlow : Continuous (fun w : ℂ => l w.re) := hl.comp Complex.continuous_re
  have hhigh : Continuous (fun w : ℂ => u w.re) := hu.comp Complex.continuous_re
  have hlim {w : ℂ} (hw : w.re ∈ Icc p.left p.right)
      (h' : w.im ∈ Ioo (p.low w.re) (p.high w.re)) :
      ∀ᶠ y in 𝓝 w, y.re ∈ Icc p.left p.right → y ∈ p.region := by
    have h₁ : l w.re < w.im := by rw [(he _ hw).1]; exact h'.1
    have h₂ : w.im < u w.re := by rw [(he _ hw).2]; exact h'.2
    filter_upwards [hlow.continuousAt.eventually_lt Complex.continuous_im.continuousAt h₁,
      Complex.continuous_im.continuousAt.eventually_lt hhigh.continuousAt h₂] with y hy hy' ht
    exact (hmem ht).mpr ⟨hy.le,hy'.le⟩
  obtain ⟨t,ht,rfl⟩ := hz
  have ht' : 1 - t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hle := strip_le h.lt h.lo h.hi h.between
  fin_cases i
  · let w := p.side 0 t
    have hw : w.re ∈ Ioo p.left p.right := interpolate h.lt ht
    have hx : w.im = p.low w.re := by simp [w,side,stripSide,stripParam,sideCoords]
    have h₂ : w.im < u w.re := by
      rw [hx,(he _ (Ioo_subset_Icc_self hw)).2]; exact h.between _ hw
    refine ⟨shear l hl,{y | y.im < 0},convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear 0,?_⟩
    filter_upwards [Complex.continuous_re.continuousAt (Icc_mem_nhds hw.1 hw.2),
      Complex.continuous_im.continuousAt.eventually_lt hhigh.continuousAt h₂] with y hy hy'
    rw [hmem hy,and_iff_left hy'.le,not_le]
    change _ ↔ (y - (l y.re : ℂ) * Complex.I).im < 0
    rw [Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,sub_neg]
  · let w := p.side 1 t
    have hw : w.re ∈ Icc p.left p.right := right_mem_Icc.mpr h.lt.le
    have hy : w.im ∈ Ioo (p.low w.re) (p.high w.re) :=
      interpolate ((hle _ hw).lt_of_ne (hi.1 rfl)) ht
    have hx : p.left < w.re := h.lt
    refine ⟨Homeomorph.refl ℂ,{y | p.right < y.re},
      convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear p.right,?_⟩
    filter_upwards [hlim hw hy,Complex.continuous_re.continuousAt
      (Ioi_mem_nhds hx)] with y h₁ h₂
    exact ⟨fun hn => lt_of_not_ge (fun h' => hn (h₁ ⟨le_of_lt h₂,h'⟩)),
      fun he' hm => not_lt_of_ge hm.1.2 he'⟩
  · let w := p.side 2 t
    have hw : w.re ∈ Ioo p.left p.right := interpolate h.lt ht'
    have hx : w.im = p.high w.re := by simp [w,side,stripSide,stripParam,sideCoords]
    have h₁ : l w.re < w.im := by
      rw [hx,(he _ (Ioo_subset_Icc_self hw)).1]; exact h.between _ hw
    refine ⟨shear u hu,{y | 0 < y.im},convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0,?_⟩
    filter_upwards [Complex.continuous_re.continuousAt (Icc_mem_nhds hw.1 hw.2),
      hlow.continuousAt.eventually_lt Complex.continuous_im.continuousAt h₁] with y hy hy'
    rw [hmem hy,and_iff_right hy'.le,not_le]
    change _ ↔ 0 < (y - (u y.re : ℂ) * Complex.I).im
    rw [Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,sub_pos]
  · let w := p.side 3 t
    have hw : w.re ∈ Icc p.left p.right := left_mem_Icc.mpr h.lt.le
    have hy : w.im ∈ Ioo (p.low w.re) (p.high w.re) :=
      interpolate ((hle _ hw).lt_of_ne (hi.2 rfl)) ht'
    have hx : w.re < p.right := h.lt
    refine ⟨Homeomorph.refl ℂ,{y | y.re < p.left},
      convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear p.left,?_⟩
    filter_upwards [hlim hw hy,Complex.continuous_re.continuousAt
      (Iio_mem_nhds hx)] with y h₁ h₂
    exact ⟨fun hn => lt_of_not_ge (fun h' => hn (h₁ ⟨h',le_of_lt h₂⟩)),
      fun he' hm => not_lt_of_ge hm.1.1 he'⟩

end Tile

variable {S : Type*} [TopologicalSpace S]

private lemma small_exterior {A U : Set S} {x : S} (hU : U ∈ 𝓝 x)
    (e : OpenPartialHomeomorph S ℂ) (hx : x ∈ e.source)
    {H : Set ℂ} (hH : Convex ℝ H)
    (he : ∀ᶠ y in 𝓝 x, y ∉ A ↔ e y ∈ H) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ A) := by
  have ht := e.map_source hx
  have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm ht).tendsto
  have hn : e.target ∩ e.symm ⁻¹' (U ∩ {y | y ∉ A ↔ e y ∈ H}) ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds ht) (hc (inter_mem hU he))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  let B := ball (e x) r
  have hm : B ⊆ e.target := fun z hz => (hs hz).1
  have hw : e.symm '' B ∈ 𝓝 x := by
    filter_upwards [e.open_source.mem_nhds hx,e.continuousAt hx (ball_mem_nhds _ hr)]
      with y hy hy'
    exact ⟨e y,hy',e.left_inv hy⟩
  refine ⟨_,hw,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hs hz).2.1
  have iffmem (z : ℂ) (hz : z ∈ B) : e.symm z ∉ A ↔ z ∈ H := by
    have h : e.symm z ∉ A ↔ e (e.symm z) ∈ H := (hs hz).2.2
    rwa [e.right_inv (hm hz)] at h
  have eq : (e.symm '' B) \ A = e.symm '' (B ∩ H) := by
    ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      exact ⟨z,⟨hz,(iffmem z hz).mp hy⟩,rfl⟩
    · rintro ⟨z,⟨hz,hm'⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,(iffmem z hz).mpr hm'⟩
  rw [eq]
  exact ((convex_ball _ _).inter hH).isPreconnected.image _
    (e.continuousOn_symm.mono (inter_subset_left.trans hm))

variable [ChartedSpace ℂ S] {F : Set (Disk S)} {P Q : PatchTile S} {i j : Fin 4} {x : S}

/-- Neighborhoods arbitrarily small in the ambient topology on the surface
can be chosen so that the part outside the tile is preconnected. -/
theorem PatchTile.Good.exterior (h : P.Good F) (hi : i ∈ P.sides)
    (hx : x ∈ P.side i '' Ioo 0 1) {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ P.area) := by
  obtain ⟨t,ht,rfl⟩ := hx
  have hs := Ioo_subset_Icc_self ht
  have hs' : P.side i t ∈ P.disk.coord.source :=
    P.disk.coord.map_target (h.fits (h.adapted.side_region i hs))
  obtain ⟨e,H,hH,he⟩ := h.adapted.flatten hi
    (show P.disk.coord (P.side i t) ∈ P.tile.side i '' Ioo 0 1 from
      ⟨t,ht,(h.side_read i hs).symm⟩)
  refine small_exterior hU (P.disk.coord.trans e.toOpenPartialHomeomorph)
    ⟨hs',mem_univ _⟩ hH ?_
  filter_upwards [P.disk.coord.open_source.mem_nhds hs',
    (P.disk.coord.continuousAt hs').eventually he] with y hy hy'
  have hm : y ∈ P.area ↔ P.disk.coord y ∈ P.tile.region :=
    ⟨fun h' => h.in_strip h',fun h' => ⟨_,h',P.disk.coord.left_inv hy⟩⟩
  exact (not_congr hm).trans hy'

variable [T2Space S]

/-- The compact parts of the boundary outside an open subinterval avoid
its interior point, so only the prescribed subarc can occur nearby. -/
theorem PatchTile.Good.local_boundary (h : Q.Good F) (hj : j ∈ Q.sides)
    (hy : x ∈ Q.side j '' Ioo 0 1) {a b : ℝ}
    (hab : Icc a b ⊆ Icc 0 1) (hx : x ∈ Q.side j '' Ioo a b) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier Q.area → y ∈ Q.side j '' Icc a b := by
  let K (k : Fin 4) := if k = j then Icc (0:ℝ) 1 \ Ioo a b else Icc 0 1
  have hK (k : Fin 4) : IsCompact (K k) ∧ K k ⊆ Icc 0 1 := by
    unfold K
    split
    · exact ⟨isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl,sdiff_subset⟩
    · exact ⟨isCompact_Icc,Subset.rfl⟩
  let bad := ⋃ k ∈ Q.sides, Q.side k '' K k
  have hc : IsCompact bad :=
    (Set.toFinite Q.sides).isCompact_biUnion fun k _ =>
      (hK k).1.image_of_continuousOn ((h.side_continuous k).mono (hK k).2)
  have hn : x ∈ badᶜ := by
    intro hm
    obtain ⟨k,_,t,ht,he⟩ := mem_iUnion₂.mp hm
    by_cases e : k = j
    · subst k
      obtain ⟨s,hs,hx'⟩ := hx
      have eq := h.side_inj hj ((hK j).2 ht) (hab (Ioo_subset_Icc_self hs))
        (he.trans hx'.symm)
      subst t
      simp [K,hs] at ht
    exact disjoint_left.mp (h.side_disjoint hj (Ne.symm e)) hy ⟨t,(hK k).2 ht,he⟩
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with y hy' hf
  rw [h.frontier_eq] at hf
  obtain ⟨k,hk,t,ht,rfl⟩ := mem_iUnion₂.mp hf
  have hnot : t ∉ K k := fun ht' => hy' (mem_biUnion hk (mem_image_of_mem _ ht'))
  by_cases e : k = j
  · subst k
    exact ⟨t,Ioo_subset_Icc_self (by simpa [K,ht] using hnot),rfl⟩
  exact (hnot (by simpa [K,e] using ht)).elim

/-- Two distinct tiles fill a neighborhood of an interior point of a
common side. The two coordinate disks may be different. -/
theorem sideNeighborhood {R : Set (PatchTile S)} (h : Partition F R)
    (hP : P ∈ R) (hQ : Q ∈ R) (hne : P ≠ Q)
    (hi : i ∈ P.sides) (hj : j ∈ Q.sides)
    (hx : x ∈ P.side i '' Ioo 0 1) (hy : x ∈ Q.side j '' Ioo 0 1)
    (hb : ∃ a b : ℝ, Icc a b ⊆ Icc 0 1 ∧ x ∈ Q.side j '' Ioo a b ∧
      Q.side j '' Icc a b ⊆ P.side i '' Icc 0 1) :
    P.area ∪ Q.area ∈ 𝓝 x := by
  obtain ⟨a,b,hab,hx',hs⟩ := hb
  have hp := h.good P hP
  have hq := h.good Q hQ
  have hxQ : x ∈ closure Q.heart := by
    rw [hq.closure_eq]
    obtain ⟨t,ht,rfl⟩ := hy
    exact ⟨_,hq.adapted.side_region j (Ioo_subset_Icc_self ht),rfl⟩
  have hu : ∀ᶠ y in 𝓝 x, y ∈ frontier Q.area → y ∈ P.area := by
    filter_upwards [hq.local_boundary hj hy hab hx'] with y hy' hf
    obtain ⟨t,ht,rfl⟩ := hs (hy' hf)
    exact ⟨_,hp.adapted.side_region i ht,rfl⟩
  obtain ⟨W,hw,hsub,hc⟩ := hp.exterior hi hx
    (show {y | y ∈ frontier Q.area → y ∈ P.area} ∈ 𝓝 x from hu)
  have cover : W \ P.area ⊆ Q.heart ∪ Q.areaᶜ := by
    intro y hy'
    by_cases hm : y ∈ Q.area
    · refine Or.inl (by_contra fun hn => hy'.2 (hsub hy'.1 ?_))
      rw [frontier,hq.interior_eq]
      exact ⟨subset_closure hm,hn⟩
    exact Or.inr hm
  have hit : ((W \ P.area) ∩ Q.heart).Nonempty := by
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hxQ W hw
    exact ⟨z,⟨hz,disjoint_left.mp (h.separate Q hQ P hP hne.symm) hz'⟩,hz'⟩
  have sub : W \ P.area ⊆ Q.heart :=
    hc.subset_left_of_subset_union (hq.interior_eq ▸ isOpen_interior)
      hq.compact.isClosed.isOpen_compl (disjoint_compl_right.mono_left hq.sub) cover hit
  exact mem_of_superset hw (fun y hy' => or_iff_not_imp_left.mpr fun hn =>
    hq.sub (sub ⟨hy',hn⟩))

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
