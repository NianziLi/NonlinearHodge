import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilLineLogarithms
import ComplexFiberBundle.Algebra.LieGroups.ComplexUnitsWinding

/-! # Character lines of a lifted principal cocycle

The universal cover of the group supplies logarithms of all character
transitions at once. The discrepancy of the lifts on a triple overlap
computes the integer Chern cocycle via the actual map of fundamental groups.
-/

noncomputable section

open Filter Set Topology TopologicalSpace ContinuousMonoidHom
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

local notation "IC" => 𝓘(ℂ, ℂ)

variable {S ι G L : Type} [TopologicalSpace S] [Group G] [Group L] [TopologicalSpace L]

/-- Transition functions transport coordinates from frame i to frame j.
Only their projections satisfy the transition law. -/
structure LiftedTransitions (p : L →* G) (U : ι → Opens S) (g : ι → ι → S → G) where
  lift : ι → ι → S → L
  continuous (i j : ι) : ContinuousOn (lift i j) (U i ∩ U j)
  projects (i j : ι) (s : S) : s ∈ U i → s ∈ U j → p (lift i j s) = g i j s
  cocycle (i j k : ι) (s : S) : s ∈ U i → s ∈ U j → s ∈ U k →
    g j k s * g i j s = g i k s

namespace LiftedTransitions

variable {p : L →* G} {U : ι → Opens S} {g : ι → ι → S → G}
  (A : LiftedTransitions p U g)

/-- The defect of the lifted transition law, extended by the identity. -/
def defect (i j k : ι) (s : S) : p.ker := by
  classical
  exact if h : s ∈ (U i : Set S) ∩ (U j : Set S) ∩ (U k : Set S) then
    ⟨A.lift j k s * A.lift i j s * (A.lift i k s)⁻¹, by
      change p _ = 1
      rw [map_mul, map_mul, map_inv, A.projects j k s h.1.2 h.2,
        A.projects i j s h.1.1 h.1.2, A.projects i k s h.1.1 h.2,
        A.cocycle i j k s h.1.1 h.1.2 h.2, mul_inv_cancel]⟩
  else 1

theorem defect_val (i j k : ι) (s : S)
    (hi : s ∈ U i) (hj : s ∈ U j) (hk : s ∈ U k) :
    (A.defect i j k s).val = A.lift j k s * A.lift i j s * (A.lift i k s)⁻¹ := by
  rw [defect, dif_pos (show s ∈ (U i : Set S) ∩ (U j : Set S) ∩ (U k : Set S)
    from ⟨⟨hi,hj⟩,hk⟩)]

variable [IsTopologicalGroup L] [SimplyConnectedSpace L] [TopologicalSpace G]
  (cover : IsCoveringMap p) (onto : Function.Surjective p)

/-- The fundamental group equivalence uses inverse endpoint displacement. -/
def obstruction (i j k : ι) (s : S) : FundamentalGroup G (1 : G) :=
  (fundamentalGroupEquivCoverKernel p cover onto).symm (A.defect i j k s)⁻¹


section Existence

include cover onto in
omit [IsTopologicalGroup L] [SimplyConnectedSpace L] in
/-- A simply connected overlap supports a continuous lift, with no
condition on values outside that overlap. -/
theorem exists_on_overlap [LocallyPathConnectedSpace S] {W : Set S}
    (hW : IsOpen W) (sc : W.Nonempty → SimplyConnectedSpace W)
    {f : S → G} (hf : ContinuousOn f W) :
    ∃ t : S → L, ContinuousOn t W ∧ ∀ s ∈ W, p (t s) = f s := by
  classical
  by_cases h : W.Nonempty
  · letI := sc h
    letI := hW.locallyPathConnectedSpace
    let x : W := ⟨h.choose, h.choose_spec⟩
    let F : C(W,G) := ⟨W.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨a,ha⟩ := onto (F x)
    obtain ⟨T, ⟨_,hT⟩, _⟩ := cover.existsUnique_continuousMap_lifts F x a ha
    let t : S → L := fun y => if hy : y ∈ W then T ⟨y,hy⟩ else 1
    have ht (y : S) (hy : y ∈ W) : t y = T ⟨y,hy⟩ := dif_pos hy
    refine ⟨t,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
    · rw [show W.domRestrict t = T by funext y; exact ht y y.property]
      exact T.continuous
    · intro y hy
      rw [ht y hy]
      exact congrFun hT ⟨y,hy⟩
  · exact ⟨fun _ => 1, continuousOn_const, fun y hy => (h ⟨y,hy⟩).elim⟩

include cover onto in
omit [IsTopologicalGroup L] [SimplyConnectedSpace L] in
/-- Construct lifts on a cover with simply connected nonempty double
intersections. In particular, no lift is required over the whole base. -/
theorem nonempty_of_simplyConnected [ChartedSpace ℂ S]
    (sc : ∀ i j, ((U i : Set S) ∩ U j).Nonempty →
      SimplyConnectedSpace ↥((U i : Set S) ∩ U j))
    (cont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
    (comp : ∀ i j k s, s ∈ U i → s ∈ U j → s ∈ U k → g j k s * g i j s = g i k s) :
    Nonempty (LiftedTransitions p U g) := by
  letI : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  choose t ht hp using fun i j => exists_on_overlap cover onto
    ((U i).isOpen.inter (U j).isOpen) (sc i j) (cont i j)
  exact ⟨⟨t,ht,fun i j s hi hj => hp i j s ⟨hi,hj⟩,comp⟩⟩

end Existence

/-- The covering obstruction is a multiplicative Čech 2-cocycle. The
centrality needed to move a defect through a transition follows from
connectedness of the covering group. -/
theorem obstruction_closed (i j k l : ι) (s : S)
    (hi : s ∈ U i) (hj : s ∈ U j) (hk : s ∈ U k) (hl : s ∈ U l) :
    A.obstruction cover onto i j l s * A.obstruction cover onto j k l s =
    A.obstruction cover onto i k l s * A.obstruction cover onto i j k s := by
  have assoc : A.defect j k l s * A.defect i j l s = A.defect i j k s * A.defect i k l s := by
    have h := Subgroup.mem_center_iff.mp
      (covering_kernel_le_center p cover (A.defect i j k s).property) (A.lift k l s)
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, A.defect_val i k l s hi hk hl,
      ← mul_assoc (A.defect i j k s).val, ← mul_assoc (A.defect i j k s).val, ← h,
      A.defect_val j k l s hj hk hl, A.defect_val i j l s hi hj hl, A.defect_val i j k s hi hj hk]
    simp only [mul_assoc, inv_mul_cancel_left]
  unfold obstruction
  rw [← map_mul, ← map_mul, ← mul_inv_rev, ← mul_inv_rev, assoc]

/-- On a connected triple intersection the obstruction has a single value. -/
theorem obstruction_eq_of_preconnected (i j k : ι)
    (h : IsPreconnected ((U i : Set S) ∩ U j ∩ U k)) {s t : S}
    (hs : s ∈ (U i : Set S) ∩ U j ∩ U k) (ht : t ∈ (U i : Set S) ∩ U j ∩ U k) :
    A.obstruction cover onto i j k s = A.obstruction cover onto i j k t := by
  have cont : ContinuousOn (fun x => (A.defect i j k x).val) ((U i : Set S) ∩ U j ∩ U k) := by
    have hjk : (U i : Set S) ∩ U j ∩ U k ⊆ (U j : Set S) ∩ U k := fun _ hx => ⟨hx.1.2,hx.2⟩
    have hik : (U i : Set S) ∩ U j ∩ U k ⊆ (U i : Set S) ∩ U k := fun _ hx => ⟨hx.1.1,hx.2⟩
    refine (((A.continuous j k).mono hjk).mul
      ((A.continuous i j).mono inter_subset_left) |>.mul
      ((A.continuous i k).mono hik).inv).congr ?_
    exact fun x hx => A.defect_val i j k x hx.1.1 hx.1.2 hx.2
  have same : A.defect i j k s = A.defect i j k t := Subtype.ext
    (cover.constOn_of_comp h cont (fun x _ y _ =>
      (show p (A.defect i j k x).val = 1 from (A.defect i j k x).property).trans
      (show p (A.defect i j k y).val = 1 from (A.defect i j k y).property).symm) hs ht)
  rw [obstruction, obstruction, same]

variable (B : LiftedTransitions p U g)

/-- The deck translation between two choices of lifts. -/
def difference (i j : ι) (s : S) : p.ker := by
  classical
  exact if h : s ∈ (U i : Set S) ∩ U j then
    ⟨B.lift i j s * (A.lift i j s)⁻¹, by
      change p _ = 1
      rw [map_mul, map_inv, B.projects i j s h.1 h.2, A.projects i j s h.1 h.2,
        mul_inv_cancel]⟩
  else 1

omit [IsTopologicalGroup L] [SimplyConnectedSpace L] [TopologicalSpace G] in
theorem difference_val (i j : ι) (s : S) (hi : s ∈ U i) (hj : s ∈ U j) :
    (A.difference B i j s).val = B.lift i j s * (A.lift i j s)⁻¹ := by
  rw [difference, dif_pos (show s ∈ (U i : Set S) ∩ U j from ⟨hi,hj⟩)]

/-- The change of lifts, in the same inverse-endpoint convention as
the obstruction cocycle. -/
def change (i j : ι) (s : S) : FundamentalGroup G (1 : G) :=
  (fundamentalGroupEquivCoverKernel p cover onto).symm (A.difference B i j s)⁻¹

theorem change_eq_of_preconnected (i j : ι)
    (h : IsPreconnected ((U i : Set S) ∩ U j)) {s t : S}
    (hs : s ∈ (U i : Set S) ∩ U j) (ht : t ∈ (U i : Set S) ∩ U j) :
    A.change cover onto B i j s = A.change cover onto B i j t := by
  have cont : ContinuousOn (fun x => (A.difference B i j x).val) ((U i : Set S) ∩ U j) :=
    ((B.continuous i j).mul (A.continuous i j).inv).congr
      (fun x hx => A.difference_val B i j x hx.1 hx.2)
  have same : A.difference B i j s = A.difference B i j t := Subtype.ext
    (cover.constOn_of_comp h cont (fun x _ y _ =>
      (show p (A.difference B i j x).val = 1 from (A.difference B i j x).property).trans
      (show p (A.difference B i j y).val = 1 from (A.difference B i j y).property).symm) hs ht)
  rw [change, change, same]

/-- Changing the lifts adds the Čech coboundary of the deck translations.
The identity with terms on opposite sides avoids
any choice of a commutative-group instance on the fundamental group. -/
theorem obstruction_change (i j k : ι) (s : S)
    (hi : s ∈ U i) (hj : s ∈ U j) (hk : s ∈ U k) :
    A.change cover onto B i k s * B.obstruction cover onto i j k s =
    A.obstruction cover onto i j k s * (A.change cover onto B i j s * A.change cover onto B j k s) := by
  have h : B.defect i j k s * A.difference B i k s =
      A.difference B j k s * A.difference B i j s * A.defect i j k s := by
    have comm := Subgroup.mem_center_iff.mp
      (covering_kernel_le_center p cover (A.difference B i j s).property) (A.lift j k s)
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [A.defect_val i j k s hi hj hk, ← mul_assoc _ (A.lift j k s * A.lift i j s),
      ← mul_assoc _ (A.lift j k s) (A.lift i j s), mul_assoc _ (A.difference B i j s).val
        (A.lift j k s), ← comm, B.defect_val i j k s hi hj hk, A.difference_val B i k s hi hk,
        A.difference_val B i j s hi hj, A.difference_val B j k s hj hk]
    simp only [mul_assoc, inv_mul_cancel_left]
  unfold change obstruction
  simp only [← map_mul, ← mul_inv_rev, h]

section Holomorphic

variable [ChartedSpace ℂ S]

/-- A continuous logarithm of a holomorphic map is holomorphic. Use the
principal branch near one after dividing by the value at the base point. -/
theorem holomorphic_log_of_exp {W : Set S} (hw : IsOpen W) {f l : S → ℂ}
    (hf : MDifferentiableOn IC IC f W) (hl : ContinuousOn l W)
    (eq : ∀ s ∈ W, Complex.exp (l s) = f s) :
    MDifferentiableOn IC IC l W := by
  intro s hs
  have hW := hw.mem_nhds hs
  let F : ℂ → ℂ := fun z => Complex.log (z / Complex.exp (l s)) + l s
  have hF : DifferentiableAt ℂ F (f s) := by
    apply DifferentiableAt.add_const
    apply DifferentiableAt.clog (differentiableAt_id.div_const _)
    change f s / Complex.exp (l s) ∈ Complex.slitPlane
    rw [← eq s hs, div_self (Complex.exp_ne_zero _)]
    exact Or.inl (by norm_num)
  have small : ∀ᶠ t in 𝓝 s, l t - l s ∈ Complex.expOpenPartialHomeomorph.source := by
    apply ((hl s hs).continuousAt hW).sub continuousAt_const |>.preimage_mem_nhds
    apply Complex.expOpenPartialHomeomorph.open_source.mem_nhds
    change l s - l s ∈ Complex.expOpenPartialHomeomorph.source
    rw [sub_self]
    change -Real.pi < (0 : ℂ).im ∧ (0 : ℂ).im < Real.pi
    simpa using And.intro (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply (hF.comp_mdifferentiableAt (hf.mdifferentiableAt hW)).congr_of_eventuallyEq
  filter_upwards [hW, small] with t ht hst
  change l t = Complex.log (f t / Complex.exp (l s)) + l s
  rw [← eq t ht, ← Complex.exp_sub, Complex.log_exp hst.1 hst.2.le, sub_add_cancel]

variable [LocallyPathConnectedSpace G] (χ : G →ₜ* ℂˣ)
  (hol : ∀ i j, MDifferentiableOn IC IC (fun s => (χ (g i j s) : ℂ)) (U i ∩ U j))

/-- Logarithms of associated line transitions, computed using the unique
lift of the character to the exponential cover. -/
def characterLogs : LineTransitionLogs (E := ℂ) U := by
  let ψ := liftCoveringHom p cover complexExponentialCover complexExponentialCover_covering χ
  let l : ι → ι → S → ℂ := fun i j s => Multiplicative.toAdd (ψ.val (A.lift i j s))
  have eq (i j : ι) (s : S) (hi : s ∈ U i) (hj : s ∈ U j) :
      Complex.exp (l i j s) = (χ (g i j s) : ℂ) := by
    change (complexExponentialCover (ψ.val (A.lift i j s)) : ℂ) = _
    rw [ψ.property, A.projects i j s hi hj]
  refine ⟨fun i j s => χ (g i j s), ?_, l, ?_, eq⟩
  · intro i j k s hi hj hk
    rw [mul_comm, ← map_mul, A.cocycle i j k s hi hj hk]
  · intro i j
    exact holomorphic_log_of_exp ((U i).isOpen.inter (U j).isOpen) (hol i j)
      (ψ.val.continuous.comp_continuousOn (A.continuous i j)) (fun s hs => eq i j s hs.1 hs.2)

/-- Čech form of the character degree formula before evaluation on the
surface. Both signs cancel, since winding uses the negative of the period
of the inverse endpoint. -/
theorem chernCocycle_eq_characterWinding (i j k : ι) (s : S)
    (hi : s ∈ U i) (hj : s ∈ U j) (hk : s ∈ U k) :
    (A.characterLogs cover χ hol).chernCocycle i j k s =
      characterWindingHom p cover onto χ (Additive.ofMul (A.obstruction cover onto i j k s)) := by
  letI : SimplyConnectedSpace (Multiplicative ℂ) := (inferInstance : SimplyConnectedSpace ℂ)
  let ψ := liftCoveringHom p cover complexExponentialCover complexExponentialCover_covering χ
  let d := A.defect i j k s
  let n := (A.characterLogs cover χ hol).chernCocycle i j k s
  let e := fundamentalGroupEquivCoverKernel p cover onto
  let e' := fundamentalGroupEquivCoverKernel complexExponentialCover
    complexExponentialCover_covering complexExponentialCover_surjective
  let h := coveringKernelHom p complexExponentialCover χ ψ.val ψ.property
  have period : Additive.ofMul (h d) = complexExponentialPeriodEquiv n := by
    apply Subtype.ext
    change ψ.val (A.defect i j k s).val = Multiplicative.ofAdd ((n : ℂ) * LineTransitionLogs.period)
    rw [A.defect_val i j k s hi hj hk, map_mul, map_mul, map_inv]
    have val := (A.characterLogs cover χ hol).period_mul_chernCocycle i j k s hi hj hk
    change (n : ℂ) * LineTransitionLogs.period =
      Multiplicative.toAdd (ψ.val (A.lift i j s)) + Multiplicative.toAdd (ψ.val (A.lift j k s)) -
        Multiplicative.toAdd (ψ.val (A.lift i k s)) at val
    rw [val, add_comm]
    rfl
  change n = -complexExponentialPeriodEquiv.symm
    (Additive.ofMul (e' (e'.symm (h (e (e.symm d⁻¹))))))
  rw [e.apply_symm_apply, e'.apply_symm_apply, map_inv]
  change n = -complexExponentialPeriodEquiv.symm (-Additive.ofMul (h d))
  rw [period, map_neg, complexExponentialPeriodEquiv.symm_apply_apply, neg_neg]

end Holomorphic
end LiftedTransitions
end NonlinearHodge.PaperGeometry.Weil
