import NonlinearBKNMorphism.Algebra.LieTheory.FiniteCubeFactors

noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace ComplexFiberBundle.Algebra.LieGroups.CubeSections

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Q L : Type*} [TopologicalSpace Q] [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [MulAction L Q]

/-- Transition by a group element depending on the basepoint through a finite cube. -/
def Moves (L : Type*) [Group L] [TopologicalSpace L] [MulAction L Q] (f g : Q → Q) : Prop :=
  ∃ u : Q → L, Factors u ∧ ∀ x, u x • f x = g x

omit [IsTopologicalGroup L] in
private theorem Moves.refl (f : Q → Q) : Moves L f f :=
  ⟨fun _ => 1,Factors.const 1,fun _ => one_smul _ _⟩

private theorem Moves.symm {f g : Q → Q} (h : Moves L f g) : Moves L g f := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu.inv,fun x => by rw [← h x]; exact inv_smul_smul _ _⟩

private theorem Moves.trans {f g h : Q → Q} (a : Moves L f g) (b : Moves L g h) :
    Moves L f h := by
  obtain ⟨u,hu,a⟩ := a
  obtain ⟨v,hv,b⟩ := b
  refine ⟨_,hv.mul hu,fun x => ?_⟩
  exact (mul_smul (v x) (u x) (f x)).trans ((congrArg (v x • ·) (a x)).trans (b x))

variable [CompactSpace Q] [T2Space Q]

private theorem cutoff {x : Q} {W : Set Q} (hw : W ∈ 𝓝 x) :
    ∃ (A : Set Q) (u : Q → I), IsOpen A ∧ x ∈ A ∧ Continuous u ∧
      (∀ y ∈ A, u y = 1) ∧ ∀ y ∉ W, ∀ᶠ z in 𝓝 y, u z = 0 := by
  obtain ⟨C,hc,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hw
  obtain ⟨B,hb,hbl,hbc⟩ := exists_mem_nhds_isClosed_subset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hc))
  obtain ⟨w,hw₀,hw₁,hwI⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hbl (disjoint_left.mpr (fun _ h₁ h₂ => h₁ (hbc h₂)))
  refine ⟨interior B,fun z => ⟨w z,hwI z⟩,isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hb,w.continuous.subtype_mk _,?_,?_⟩
  · exact fun _ hy => Subtype.ext (hw₁ (interior_subset hy))
  · intro y hy
    filter_upwards [hcl.isOpen_compl.mem_nhds (show y ∈ Cᶜ from fun h => hy (hsub h))]
      with z hz
    exact Subtype.ext (hw₀ (show z ∈ (interior C)ᶜ from fun h => hz (interior_subset h)))

private theorem all_times (t : I) {T : Set I} (hT : T ∈ 𝓝 t) :
    ∀ᶠ r in 𝓝 t, ∀ j : I, Icc.convexComb t r j ∈ T := by
  let g : I × I → I := fun z => Icc.convexComb t z.1 z.2
  have hg : Continuous g := Icc.continuous_convexComb_prod.comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨U,V,ho,_,htu,hV,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) (isCompact_univ (X := I))
    (isOpen_interior.preimage hg) (by
      rintro ⟨r,j⟩ ⟨hr,_⟩
      change r = t at hr
      subst r
      simpa only [mem_preimage,g,Icc.convexComb_eq] using mem_interior_iff_mem_nhds.mpr hT)
  filter_upwards [ho.mem_nhds (htu (mem_singleton t))] with r hr
  exact fun j => interior_subset (h (show (r,j) ∈ U ×ˢ V from ⟨hr,hV (mem_univ _)⟩))

/-- On a short time interval one local section carries all points in one base patch. -/
private theorem patch (q : Q) (sec : ∀ y : Q, ∃ liftF : Q → L,
      ∀ᶠ z in 𝓝 y, ContinuousAt liftF z ∧ liftF z • q = z)
    {U : Set L} (hU : U ∈ 𝓝 1)
    (H : I × Q → Q) (hH : Continuous H) (t : I) (x : Q) :
    ∃ (A : Set Q) (b : Q → I) (liftF : Q → L), IsOpen A ∧ x ∈ A ∧ Continuous b ∧
      (∀ y ∈ A, b y = 1) ∧
      ∀ᶠ r in 𝓝 t, ∀ y : Q, (∀ᶠ z in 𝓝 y, b z = 0) ∨
        ∀ i j : I, let p := H (Icc.convexComb t r i,y)
                   let s := H (Icc.convexComb t r j,y)
                   ContinuousAt liftF p ∧ liftF p • q = p ∧ liftF p * (liftF s)⁻¹ ∈ U := by
  obtain ⟨liftF,hliftF⟩ := sec (H (t,x))
  let v := H (t,x)
  have hc : ContinuousAt liftF v := hliftF.self_of_nhds.1
  have h₀ : ContinuousAt (fun z : Q × Q => liftF z.1 * (liftF z.2)⁻¹) (v,v) :=
    (hc.comp (f := Prod.fst) (x := (v,v)) continuous_fst.continuousAt).mul
      (hc.comp (f := Prod.snd) (x := (v,v)) continuous_snd.continuousAt).inv
  have h₁ : (fun z : Q × Q => liftF z.1 * (liftF z.2)⁻¹) ⁻¹' U ∈ 𝓝 (v,v) :=
    h₀.preimage_mem_nhds (by change U ∈ 𝓝 (liftF v * (liftF v)⁻¹); rw [mul_inv_cancel]; exact hU)
  obtain ⟨B,hB,C,hC,hBC⟩ := mem_nhds_prod_iff.mp h₁
  obtain ⟨T,hT,W,hW,hTW⟩ := mem_nhds_prod_iff.mp
    ((hH.continuousAt (x := (t,x))).preimage_mem_nhds
      (inter_mem hliftF (inter_mem hB hC)))
  obtain ⟨A,b,ha,hx,hb,hb₁,hb₀⟩ := cutoff hW
  refine ⟨A,b,liftF,ha,hx,hb,hb₁,?_⟩
  filter_upwards [all_times t hT] with r hr
  intro y
  by_cases hy : y ∈ W
  · right
    intro i j
    have h (k : I) := hTW (show (Icc.convexComb t r k,y) ∈ T ×ˢ W from ⟨hr k,hy⟩)
    exact ⟨(h i).1.1,(h i).1.2,hBC (show (_,_) ∈ B ×ˢ C from ⟨(h i).2.1,(h j).2.2⟩)⟩
  · exact Or.inl (hb₀ y hy)

/-- Taking successive maxima of the cutoffs advances the homotopy one patch
at a time. Where a new cutoff vanishes the two section values cancel,
even if that section is discontinuous outside its own patch. -/
private theorem advance (q : Q) (sec : ∀ y : Q, ∃ s : Q → L,
      ∀ᶠ z in 𝓝 y, ContinuousAt s z ∧ s z • q = z)
    {U : Set L} (hU : U ∈ 𝓝 1)
    (small : ∀ u : Q → L, Continuous u → (∀ x, u x ∈ U) → Factors u)
    (H : I × Q → Q) (hH : Continuous H) (t : I) :
    ∀ᶠ r in 𝓝 t, Moves L (fun x => H (t,x)) (fun x => H (r,x)) := by
  classical
  choose A b s ha hx hb hb₁ hp using patch q sec hU H hH t
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover A ha
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  filter_upwards [(eventually_all_finset S).mpr (fun x _ => hp x)] with r hr
  let F (T : Finset Q) (x : Q) := H (Icc.convexComb t r (T.sup b x),x)
  have hc (T : Finset Q) : Continuous (F T) :=
    hH.comp (((Icc.continuous_convexComb t r).comp
      (Continuous.finset_sup (fun x _ => hb x))).prodMk continuous_id)
  have adv (T : Finset Q) (hT : T ⊆ S) : Moves L (fun x => H (t,x)) (F T) := by
    induction T using Finset.induction_on with
    | empty =>
      have e : F ∅ = (fun x => H (t,x)) := by
        ext x
        change H (Icc.convexComb t r 0,x) = H (t,x)
        rw [Icc.convexComb_zero]
      rw [e]
      exact Moves.refl _
    | @insert i T _ ih =>
      apply (ih (Finset.Subset.trans (Finset.subset_insert _ _) hT)).trans
      let R := insert i T
      let u := fun x => s i (F R x) * (s i (F T x))⁻¹
      have unit (x : Q) (hz : b i x = 0) : F R x = F T x := by
        have e : R.sup b x = T.sup b x := by
          change (insert i T).sup b x = T.sup b x
          rw [Finset.sup_insert,Pi.sup_apply,hz]
          exact bot_sup_eq _
        unfold F
        rw [e]
      have one (x : Q) (hz : b i x = 0) : u x = 1 := by
        unfold u
        rw [unit x hz,mul_inv_cancel]
      have hi := hr i (hT (Finset.mem_insert_self _ _))
      have all (x : Q) : ContinuousAt u x ∧ u x ∈ U ∧ u x • F T x = F R x := by
        rcases hi x with hz | hj
        · have h := hz.self_of_nhds
          refine ⟨continuousAt_const.congr_of_eventuallyEq (hz.mono (fun y hy => one y hy)),?_,?_⟩
          · rw [one x h]
            exact mem_of_mem_nhds hU
          · rw [one x h,one_smul,unit x h]
        · have p : ContinuousAt (s i) (F R x) ∧ s i (F R x) • q = F R x ∧ u x ∈ U :=
            hj (R.sup b x) (T.sup b x)
          have v : ContinuousAt (s i) (F T x) ∧ s i (F T x) • q = F T x :=
            ⟨(hj (T.sup b x) 0).1,(hj (T.sup b x) 0).2.1⟩
          refine ⟨(p.1.comp (f := F R) (hc R).continuousAt).mul
            (v.1.comp (f := F T) (hc T).continuousAt).inv,p.2.2,?_⟩
          change (s i (F R x) * (s i (F T x))⁻¹) • F T x = F R x
          have e : (s i (F T x))⁻¹ • F T x = q := by
            exact inv_smul_eq_iff.mpr v.2.symm
          rw [mul_smul,e,p.2.1]
      exact ⟨u,small u (continuous_iff_continuousAt.mpr (fun x => (all x).1))
        (fun x => (all x).2.1),fun x => (all x).2.2⟩
  have e : F S = fun x => H (r,x) := by
    ext x
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    have le : b i x ≤ S.sup b x := Finset.le_sup (f := b) hi x
    rw [hb₁ i x hix] at le
    have eq : S.sup b x = 1 := le_antisymm le_top le
    unfold F
    rw [eq,Icc.convexComb_one]
  exact e ▸ adv S (Finset.Subset.refl S)

/-- A section of the orbit map over a contractible compact homogeneous space,
with a simultaneous factorization through a single finite-dimensional cube. -/
theorem sectionThroughCube (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V L] [ContractibleSpace Q]
    (q : Q) (sec : ∀ y : Q, ∃ s : Q → L,
      ∀ᶠ z in 𝓝 y, ContinuousAt s z ∧ s z • q = z) :
    ∃ u : Q → L, Factors u ∧ ∀ x, u x • q = x := by
  obtain ⟨y,⟨H⟩⟩ := id_nullhomotopic Q
  obtain ⟨U,hU,small⟩ := smallMaps (Q := Q) (L := L) V
  let R := fun t r : I => Moves L (fun x => H (t,x)) (fun x => H (r,x))
  have h : R 1 0 := isPreconnected_univ.induction₂ R
    (fun t _ => (advance q sec hU small H H.continuous t).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ a b => Moves.trans a b)
    (fun _ _ _ _ a => Moves.symm a) (mem_univ _) (mem_univ _)
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨s,hs⟩ := sec y
  refine ⟨_,hu.mul (Factors.const (s y)),fun x => ?_⟩
  rw [mul_smul,hs.self_of_nhds.2]
  have a : H (1,x) = y := H.apply_one x
  have b : H (0,x) = x := H.apply_zero x
  exact ((congrArg (u x • ·) a.symm).trans (e x)).trans b

end ComplexFiberBundle.Algebra.LieGroups.CubeSections
end
