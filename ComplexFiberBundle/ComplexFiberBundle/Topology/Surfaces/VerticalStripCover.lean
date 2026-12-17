import ComplexFiberBundle.Topology.Surfaces.CurvedTrapezoid
import ComplexFiberBundle.Topology.Surfaces.VerticalGraphOrder

noncomputable section
open Set Metric
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

variable {ι : Type*} {a b : ℝ}

/-- Pairs of graphs bounding a single vertical gap. There is no
restriction on how many graphs may coincide at either endpoint. -/
def slabPairs (a b : ℝ) (f : ι → ℝ → ℝ) : Set (ι × ι) :=
  {p | ∀ t ∈ Ioo a b, f p.1 t < f p.2 t ∧
    ∀ i, f i t ≤ f p.1 t ∨ f p.2 t ≤ f i t}

variable {f : ι → ℝ → ℝ} {p q : ι × ι}

theorem slab_avoids (hp : p ∈ slabPairs a b f) {z : ℂ}
    (hz : z ∈ openStrip a b (f p.1) (f p.2)) (i : ι) : z.im ≠ f i z.re := by
  rcases (hp z.re hz.1).2 i with h | h
  · exact (h.trans_lt hz.2.1).ne'
  · exact (hz.2.2.trans_le h).ne

theorem slab_order (hne : ∀ t ∈ Ioo a b, Function.Injective (fun i => f i t))
    (hp : p ∈ slabPairs a b f) (hq : q ∈ slabPairs a b f) (hpq : p ≠ q)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    f p.2 x ≤ f q.1 x ∨ f q.2 x ≤ f p.1 x := by
  have h₁ := (hp x hx).2
  have h₂ := (hq x hx).2
  by_contra! h
  have hlow : f p.1 x = f q.1 x :=
    le_antisymm ((h₂ p.1).resolve_right h.2.not_ge) ((h₁ q.1).resolve_right h.1.not_ge)
  have hhigh : f p.2 x = f q.2 x :=
    le_antisymm ((h₁ q.2).resolve_left h.2.not_ge) ((h₂ p.2).resolve_left h.1.not_ge)
  exact hpq (Prod.ext (hne x hx hlow) (hne x hx hhigh))

theorem slab_disjoint (hne : ∀ t ∈ Ioo a b, Function.Injective (fun i => f i t))
    (hp : p ∈ slabPairs a b f) (hq : q ∈ slabPairs a b f) (hpq : p ≠ q) :
    Disjoint (openStrip a b (f p.1) (f p.2)) (strip a b (f q.1) (f q.2)) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  rcases slab_order hne hp hq hpq hz.1 with h|h
  · exact hz.2.2.not_ge (h.trans hw.2.1)
  · exact hz.2.1.not_ge (hw.2.2.trans h)

theorem slabPairs_finite [Finite ι] (a b : ℝ) (f : ι → ℝ → ℝ) :
    (slabPairs a b f).Finite := Set.toFinite _

variable [Fintype ι]

theorem slabPairs_cover (hab : a < b)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hne : ∀ t ∈ Ioo a b, Function.Injective (fun i => f i t))
    (z : ℂ) (hz : z.re ∈ Icc a b) {i j : ι} (hij : i ≠ j)
    (h : z.im ∈ Icc (f i z.re) (f j z.re)) :
    ∃ p ∈ slabPairs a b f, z ∈ strip a b (f p.1) (f p.2) := by
  obtain ⟨e,ho,hc⟩ := verticalGraphOrder hab f hf hne
  obtain ⟨l,r,⟨hlr,hgap⟩,hm⟩ :=
    adjacent_Icc (hc z.re hz) (e.symm.injective.ne hij)
      (z := z.im) (by simpa only [Equiv.apply_symm_apply] using h)
  refine ⟨(e l,e r),?_,hz,hm⟩
  intro t ht
  refine ⟨ho t ht hlr,?_⟩
  intro k
  obtain ⟨k,rfl⟩ := e.surjective k
  exact (hgap k).imp (fun h => (ho t ht).monotone h) (fun h => (ho t ht).monotone h)

/-- In a closed vertical slab all heights bracketed by two different graphs
are covered by consecutive closed disks. Even their contacts with the
interior of another disk are excluded. -/
theorem slabCover (hab : a < b) (f : ι → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hne : ∀ t ∈ Ioo a b, Function.Injective (fun i => f i t)) :
    ∃ T : Set (ι × ι),
      (∀ p ∈ T, ∀ t ∈ Ioo a b, f p.1 t < f p.2 t) ∧
      (∀ p ∈ T, ∀ z ∈ openStrip a b (f p.1) (f p.2), ∀ i, z.im ≠ f i z.re) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
        Disjoint (openStrip a b (f p.1) (f p.2)) (strip a b (f q.1) (f q.2))) ∧
      ∀ z : ℂ, z.re ∈ Icc a b → ∀ i j, i ≠ j →
        z.im ∈ Icc (f i z.re) (f j z.re) → ∃ p ∈ T, z ∈ strip a b (f p.1) (f p.2) := by
  exact ⟨slabPairs a b f,fun _ hp t ht => (hp t ht).1,
    fun _ hp _ hz => slab_avoids hp hz,
    fun _ hp _ hq => slab_disjoint hne hp hq,
    fun z hz _ _ hij => slabPairs_cover hab hf hne z hz hij⟩

/-- Existence and uniqueness of the face immediately above a given graph
are detected by comparing heights at any one interior abscissa. -/
theorem slab_upper_unique (hab : a < b) (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hne : ∀ t ∈ Ioo a b, Function.Injective (fun i => f i t))
    {x : ℝ} (hx : x ∈ Ioo a b) (i : ι) :
    (∃ j, f i x < f j x) ↔ ∃! j, (i,j) ∈ slabPairs a b f := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨e,ho,_⟩ := verticalGraphOrder hab f hf hne
    obtain ⟨l,rfl⟩ := e.surjective i
    obtain ⟨k,rfl⟩ := e.surjective j
    have hlk : l < k := (ho x hx).lt_iff_lt.mp hj
    obtain ⟨r,hr,hm⟩ := (Set.toFinite (Ioi l)).exists_minimal ⟨k,hlk⟩
    have hp : (e l,e r) ∈ slabPairs a b f := by
      intro t ht
      refine ⟨ho t ht (show l < r from hr),?_⟩
      intro i
      obtain ⟨i,rfl⟩ := e.surjective i
      rcases le_or_gt i l with hil|hli
      · exact Or.inl ((ho t ht).monotone hil)
      · exact Or.inr ((ho t ht).monotone (le_of_not_gt fun hi => hi.not_ge (hm hli hi.le)))
    refine ⟨e r,hp,?_⟩
    intro s hs
    by_contra hne'
    have hneq : (e l,s) ≠ (e l,e r) := fun h => hne' (congrArg Prod.snd h)
    exact (slab_order hne hs hp hneq hx).elim (hs x hx).1.not_ge (hp x hx).1.not_ge
  · rintro ⟨j,hj,_⟩
    exact ⟨j,(hj x hx).1⟩

/-- The corresponding incidence statement for the face below a graph. -/
theorem slab_lower_unique (hab : a < b) (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hne : ∀ t ∈ Ioo a b, Function.Injective (fun i => f i t))
    {x : ℝ} (hx : x ∈ Ioo a b) (i : ι) :
    (∃ j, f j x < f i x) ↔ ∃! j, (j,i) ∈ slabPairs a b f := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨e,ho,_⟩ := verticalGraphOrder hab f hf hne
    obtain ⟨r,rfl⟩ := e.surjective i
    obtain ⟨k,rfl⟩ := e.surjective j
    have hkr : k < r := (ho x hx).lt_iff_lt.mp hj
    obtain ⟨l,hl,hm⟩ := (Set.toFinite (Iio r)).exists_maximal ⟨k,hkr⟩
    have hp : (e l,e r) ∈ slabPairs a b f := by
      intro t ht
      refine ⟨ho t ht (show l < r from hl),?_⟩
      intro i
      obtain ⟨i,rfl⟩ := e.surjective i
      rcases lt_or_ge i r with hir|hri
      · exact Or.inl ((ho t ht).monotone (le_of_not_gt fun hi => hi.not_ge (hm hir hi.le)))
      · exact Or.inr ((ho t ht).monotone hri)
    refine ⟨e l,hp,?_⟩
    intro s hs
    by_contra hne'
    have hneq : (s,e r) ≠ (e l,e r) := fun h => hne' (congrArg Prod.fst h)
    exact (slab_order hne hs hp hneq hx).elim (hp x hx).1.not_ge (hs x hx).1.not_ge
  · rintro ⟨j,hj,_⟩
    exact ⟨j,(hj x hx).1⟩

/-- Every point of the slab bracketed by graph heights, strictly between
the vertical seams and off the graphs, lies in exactly one open face. -/
theorem slab_open_unique (hab : a < b)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hne : ∀ t ∈ Ioo a b, Function.Injective (fun i => f i t))
    {z : ℂ} (hz : z.re ∈ Ioo a b) {i j : ι}
    (h : z.im ∈ Icc (f i z.re) (f j z.re)) (off : ∀ k, z.im ≠ f k z.re) :
    ∃! p : ι × ι, p ∈ slabPairs a b f ∧ z ∈ openStrip a b (f p.1) (f p.2) := by
  have hij : i ≠ j := by
    rintro rfl
    exact off i (le_antisymm h.2 h.1)
  obtain ⟨p,hp,hpz⟩ := slabPairs_cover hab hf hne z ⟨hz.1.le,hz.2.le⟩ hij h
  have ho : z ∈ openStrip a b (f p.1) (f p.2) :=
    ⟨hz,lt_of_le_of_ne hpz.2.1 (off p.1).symm,lt_of_le_of_ne hpz.2.2 (off p.2)⟩
  refine ⟨p,⟨hp,ho⟩,?_⟩
  rintro q ⟨hq,hqz⟩
  by_contra hneq
  exact Set.disjoint_left.mp (slab_disjoint hne hq hp hneq) hqz hpz

/-- Coverage is exact, including singular endpoint fibers. For zero or
one graph both sides are empty. -/
theorem slab_union (hab : a < b)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hne : ∀ t ∈ Ioo a b, Function.Injective (fun i => f i t)) :
    (⋃ p ∈ slabPairs a b f, strip a b (f p.1) (f p.2)) =
      {z : ℂ | z.re ∈ Icc a b ∧ ∃ i j, i ≠ j ∧ z.im ∈ Icc (f i z.re) (f j z.re)} := by
  ext z
  simp only [mem_iUnion,mem_ofPred_eq]
  constructor
  · rintro ⟨p,hp,hpz⟩
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hab
    refine ⟨hpz.1,p.1,p.2,?_,hpz.2⟩
    exact fun he => (hp t ht).1.ne (congrArg (fun i => f i t) he)
  · rintro ⟨hz,i,j,hij,h⟩
    obtain ⟨p,hp,hpz⟩ := slabPairs_cover hab hf hne z hz hij h
    exact ⟨p,hp,hpz⟩

omit [Fintype ι] in
/-- Topology of the closed faces, with their ambient interior and boundary. -/
theorem slab_disk (hab : a < b) (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hp : p ∈ slabPairs a b f) :
    let S := strip a b (f p.1) (f p.2)
    IsCompact S ∧ interior S = openStrip a b (f p.1) (f p.2) ∧
    closure (interior S) = S ∧
    ∃ e : ↥S ≃ₜ ↥(closedBall (0:ℂ) 1),
      (∀ z, (e z).val ∈ ball 0 1 ↔ z.val ∈ interior S) ∧
      ∀ z, (e z).val ∈ sphere 0 1 ↔ z.val ∈ frontier S := by
  have h (x : ℝ) (hx : x ∈ Ioo a b) := (hp x hx).1
  have hi := strip_interior (hf p.1) (hf p.2)
  obtain ⟨e,he,he'⟩ := strip_disk hab (hf p.1) (hf p.2) h
  refine ⟨strip_compact hab (hf p.1) (hf p.2) h,hi,?_,e,?_,he'⟩
  · rw [hi]
    exact closure_openStrip hab (hf p.1) (hf p.2) h
  · intro z
    rw [hi]
    exact he z

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
