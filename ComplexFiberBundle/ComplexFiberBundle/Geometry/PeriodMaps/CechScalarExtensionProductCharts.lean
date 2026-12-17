import ComplexFiberBundle.Geometry.PeriodMaps.HolomorphicCoefficientGerms
import Mathlib.Algebra.Module.TransferInstance

noncomputable section
open Filter Topology TensorProduct
open scoped Manifold TensorProduct
namespace ComplexFiberBundle.Geometry.PeriodMaps
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
universe u v w d h
variable {S : Type u} [TopologicalSpace S]
  {Y : Type d} [TopologicalSpace Y]
  (E : Type w) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (F : Type h) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
  (C : Type v) [TopologicalSpace C] [CompactSpace C] [RegularSpace C]

section OrdinaryOperations

variable {A : Type w} [AddCommGroup A] {R : Type d} [CommRing R]
  {s : S} {P : ∀ z : S, Germ (𝓝 z) A → Prop}

theorem GermCoordinates.read_write (M : GermCoordinates s P R) (u : R) :
    M.read (M.write u) = u :=
  M.inj (M.write_read _ (M.allowed u))

/-- The transported module laws are the ordinary Čech laws. On any
common refinement, a representative whose entries are the indicated
linear combinations on the overlaps gives exactly the combination of
the two classes. The formula applies to both ℤ and the analytic ring. -/
theorem ordinaryCechOperations (hP : BaseGermsLocal s P)
    (M : GermCoordinates s P R) (p q r : ProductOne C s P)
    (i : r.D.J → p.D.J) (j : r.D.J → q.D.J)
    (hi : ∀ l, r.D.patch l ⊆ p.D.patch (i l))
    (hj : ∀ l, r.D.patch l ⊆ q.D.patch (j l))
    (a b : R) (h : ∀ l m, ∀ x ∈ interior (r.D.patch l) ∩ interior (r.D.patch m),
      (r.toFiber hP).val l m x = M.write
        (a • M.read ((p.toFiber hP).val (i l) (i m) x) +
         b • M.read ((q.toFiber hP).val (j l) (j m) x))) :
    productCechComparison C hP M (Quot.mk ProductOne.refines r) =
    a • productCechComparison C hP M (Quot.mk ProductOne.refines p) +
    b • productCechComparison C hP M (Quot.mk ProductOne.refines q) := by
  obtain ⟨u,hu⟩ := (p.toFiber hP).exists_presentation M R
  obtain ⟨v,hv⟩ := (q.toFiber hP).exists_presentation M R
  rw [productCechComparison_mk hP M p u hu, productCechComparison_mk hP M q v hv,
    ← map_smul, ← map_smul, ← map_add]
  apply productCechComparison_mk
  obtain ⟨U,hU,eU⟩ := hu
  obtain ⟨V,hV,eV⟩ := hv
  refine ⟨fun l x => a • U (i l) x + b • V (j l) x, ?_, ?_⟩
  · intro l x hx
    refine ((hU (i l) x (interior_mono (hi l) hx)).and
      (hV (j l) x (interior_mono (hj l) hx))).mono ?_
    intro y hy
    change a • u.val (x,y) + b • v.val (x,y) = _
    rw [hy.1, hy.2, smul_sub, smul_sub, sub_add_sub_comm]
  · intro l m x hx
    have hp := eU (i l) (i m) x
      ⟨interior_mono (hi l) hx.1, interior_mono (hi m) hx.2⟩
    have hq := eV (j l) (j m) x
      ⟨interior_mono (hj l) hx.1, interior_mono (hj m) hx.2⟩
    rw [h l m x hx, ← hp, ← hq, M.read_write, M.read_write,
      smul_sub, smul_sub, sub_add_sub_comm]

end OrdinaryOperations

section Family
variable {X : Type v} [TopologicalSpace X]
  {D : Type w} [TopologicalSpace D] {s : S} {f : X → S}

/-- Topological chart of a family near s. The open set is allowed to
depend on s. D will be the compact fiber over s in the final result. -/
structure FamilyChart (f : X → S) (s : S) (D : Type w) [TopologicalSpace D] where
  U : Set S
  openSet : IsOpen U
  center : s ∈ U
  chart : ↥(f ⁻¹' U) ≃ₜ (↥U × D)
  over : ∀ z, (chart z).1.val = f z.val

theorem FamilyChart.symm_over (b : FamilyChart f s D) (q : ↥b.U × D) :
    f (b.chart.symm q).val = q.1.val := by
  rw [← b.over, b.chart.apply_symm_apply]

abbrev ChangedSpace (f : X → S) (g : Y → S) := {p : Y × X // g p.1 = f p.2}

def changedProjection (f : X → S) (g : Y → S) (p : ChangedSpace f g) : Y := p.val.1

variable (g : Y → S) (hg : Continuous g) {t : Y}

def sourcePoint (b : FamilyChart f (g t) D)
    (p : ↥(changedProjection f g ⁻¹' (g ⁻¹' b.U))) : ↥(f ⁻¹' b.U) :=
  ⟨p.val.val.2, by
    change f p.val.val.2 ∈ b.U
    rw [← p.val.property]
    exact p.property⟩

def targetPoint (b : FamilyChart f (g t) D) (p : ↥(g ⁻¹' b.U) × D) :
    ↥b.U × D := (⟨g p.1.val,p.1.property⟩, p.2)

def FamilyChart.change (hg : Continuous g) (b : FamilyChart f (g t) D) :
    FamilyChart (changedProjection f g) t D where
  U := g ⁻¹' b.U
  openSet := b.openSet.preimage hg
  center := b.center
  chart :=
    { toFun := fun p =>
        (⟨p.val.val.1,p.property⟩,(b.chart (sourcePoint g b p)).2)
      invFun := fun p =>
        ⟨⟨(p.1.val,(b.chart.symm (targetPoint g b p)).val),
          (b.symm_over (targetPoint g b p)).symm⟩,p.1.property⟩
      left_inv := by
        intro p
        have he : targetPoint g b (⟨p.val.val.1,p.property⟩,
            (b.chart (sourcePoint g b p)).2) = b.chart (sourcePoint g b p) := by
          refine Prod.ext ?_ rfl
          apply Subtype.ext
          rw [b.over]
          exact p.val.property
        apply Subtype.ext
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change (b.chart.symm (targetPoint g b
          (⟨p.val.val.1,p.property⟩,(b.chart (sourcePoint g b p)).2))).val = p.val.val.2
        rw [he, b.chart.symm_apply_apply]
        rfl
      right_inv := by
        intro p
        refine Prod.ext rfl ?_
        change (b.chart (b.chart.symm (targetPoint g b p))).2 = p.2
        rw [b.chart.apply_symm_apply]
        rfl
      continuous_toFun := by
        unfold sourcePoint
        fun_prop
      continuous_invFun := by
        unfold targetPoint
        fun_prop }
  over := fun _ => rfl

theorem change_commutes (hg : Continuous g) (b : FamilyChart f (g t) D)
    (p : ↥(g ⁻¹' b.U) × D) :
    ((b.change g hg).chart.symm p).val.val.2 =
      (b.chart.symm (targetPoint g b p)).val := rfl


/-- Pull an arbitrary cover of the actual fiber back along a
trivialization. These are subsets of the ambient product, so one can
shrink the base by a neighborhood in S, not merely in a chart. -/
def FamilyChart.patch (b : FamilyChart f s D) (A : Set X) : Set (S × D) :=
  Prod.map (Subtype.val : ↥b.U → S) (id : D → D) ''
    ((fun p => (b.chart.symm p).val) ⁻¹' A)

theorem FamilyChart.cofinal [CompactSpace D] [RegularSpace D]
    (b : FamilyChart f s D) {ι : Type h} (A : ι → Set X)
    (hA : ∀ x, f x = s → ∃ i, A i ∈ 𝓝 x) :
    ∃ (U : Set S) (J : Finset (↥(Set.univ : Set D))) (V : ↥(Set.univ : Set D) → Set D)
        (r : ↥(Set.univ : Set D) → ι),
      IsOpen U ∧ s ∈ U ∧ (∀ j, IsOpen (V j)) ∧
      Set.univ ⊆ ⋃ j ∈ J, V j ∧
      ∀ j ∈ J, U ×ˢ closure (V j) ⊆ b.patch (A (r j)) := by
  apply finiteProductRefinement s isCompact_univ (fun i => b.patch (A i))
  intro y
  let p : ↥b.U × D := (⟨s,b.center⟩,y.val)
  obtain ⟨i,hi⟩ := hA (b.chart.symm p).val (b.symm_over p)
  refine ⟨i,?_⟩
  have hop : IsOpenMap (Subtype.val : ↥b.U → S) :=
    b.openSet.isOpenEmbedding_subtypeVal.isOpenMap
  have hc : Continuous (fun z => (b.chart.symm z).val) :=
    continuous_subtype_val.comp b.chart.symm.continuous
  exact (hop.prodMap (IsOpenMap.id (X := D))).image_mem_nhds
    (hc.continuousAt.preimage_mem_nhds (x := p) hi)


/-- A representative on the total space in chart coordinates, extended
by zero off the chart. Only its germ around the fiber is ever used. -/
def FamilyChart.sectionValue (b : FamilyChart f s D)
    {A : Type h} [Zero A] (a : X → A) (z : S × D) : A := by
  classical
  exact if h : z.1 ∈ b.U then a (b.chart.symm (⟨z.1,h⟩,z.2)).val else 0

theorem change_section (hg : Continuous g) (b : FamilyChart f (g t) D)
    {A : Type h} [Zero A] (a : X → A) (z : Y × D) :
    (b.change g hg).sectionValue (fun p => a p.val.2) z =
      b.sectionValue a (g z.1,z.2) := by
  classical
  unfold FamilyChart.sectionValue
  by_cases hz : g z.1 ∈ b.U
  · have h : z.1 ∈ (b.change g hg).U := hz
    rw [dite_eq_left h,dite_eq_left hz]
    rfl
  · have h : z.1 ∉ (b.change g hg).U := hz
    rw [dite_eq_right h,dite_eq_right hz]

/-- The chosen chart fiber actually parametrizes the fiber of f. -/
def FamilyChart.fiber (b : FamilyChart f s D) : D ≃ₜ {x : X // f x = s} where
  toFun d := ⟨(b.chart.symm (⟨s,b.center⟩,d)).val,b.symm_over _⟩
  invFun x := (b.chart ⟨x.val, by change f x.val ∈ b.U; rw [x.property]; exact b.center⟩).2
  left_inv d := by
    change (b.chart (b.chart.symm (⟨s,b.center⟩,d))).2 = _
    rw [b.chart.apply_symm_apply]
  right_inv x := by
    let p : ↥(f ⁻¹' b.U) := ⟨x.val, by change f x.val ∈ b.U; rw [x.property]; exact b.center⟩
    have he : (⟨s,b.center⟩,(b.chart p).2) = b.chart p := by
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      rw [b.over]
      exact x.property.symm
    apply Subtype.ext
    change (b.chart.symm (⟨s,b.center⟩,(b.chart p).2)).val = x.val
    rw [he,b.chart.symm_apply_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Family

/-- A stalk of the integral first higher direct image, computed as
the neighborhood colimit of Čech cohomology in a product chart. -/
def CechZ (C : Type v) [TopologicalSpace C] (s : S) :=
  ProductCechHOne C s integerGerms
def CechO (C : Type v) [TopologicalSpace C] (s : S) :=
  ProductCechHOne C s (analyticGerms E)

def coordsZ (s : S) : CechZ C s ≃ DiagonalHOne ℤ C ℤ := integralComparison C s
def coordsO (s : S) : CechO E C s ≃
    DiagonalHOne (AnalyticStalk E s) C (AnalyticStalk E s) := holComparison E C s

instance groupZ (s : S) : AddCommGroup (CechZ C s) :=
  (coordsZ C s).addCommGroup
instance groupO (s : S) : AddCommGroup (CechO E C s) :=
  (coordsO E C s).addCommGroup
instance stalkModule (s : S) : Module (AnalyticStalk E s) (CechO E C s) :=
  AddEquiv.module _ (coordsO E C s).addEquiv

def linearZ (s : S) : CechZ C s ≃ₗ[ℤ] DiagonalHOne ℤ C ℤ :=
  (coordsZ C s).addEquiv.toIntLinearEquiv
def linearO (s : S) : CechO E C s ≃ₗ[AnalyticStalk E s]
    DiagonalHOne (AnalyticStalk E s) C (AnalyticStalk E s) :=
  AddEquiv.linearEquiv _ (coordsO E C s).addEquiv

def holClass (s : S) (x : ProductCechHOne C s (analyticGerms E)) : CechO E C s := x

/-- η written with the scalar factor first. -/
def coefficientIso (s : S) :
    AnalyticStalk E s ⊗[ℤ] CechZ C s ≃ₗ[AnalyticStalk E s] CechO E C s :=
  ((linearZ C s).baseChange ℤ _ _ _).trans
    ((diagonalExtension C (AnalyticStalk E s)).trans (linearO E C s).symm)

/-- The image of an integral cocycle is its entrywise image, with no
change of representative before applying the inclusion. -/
theorem coefficientIso_tmul (s : S) (a : AnalyticStalk E s) (x : CechZ C s) :
    coefficientIso E C s (a ⊗ₜ[ℤ] x) =
      a • holClass E C s (productCechPull (C := C) id continuous_id
        (Int.castRingHom ℂ).toAddMonoidHom (analytic_int E S) s x) := by
  apply (linearO E C s).injective
  rw [coefficientIso, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul,
    diagonalExtension_tmul, map_smul]
  exact congrArg (fun z => a • z) (inclusion_comparison E C s x).symm

def integralBaseIso (s : S) (t : Y) : CechZ C s ≃ₗ[ℤ] CechZ C t :=
  (linearZ C s).trans (linearZ C t).symm

theorem integralBaseIso_apply (g : Y → S) (hg : Continuous g) (t : Y)
    (x : CechZ C (g t)) :
    integralBaseIso C (g t) t x =
      (productCechPull (C := C) g hg (AddMonoidHom.id ℤ)
        (pullsIntegerGerms g hg) t x : CechZ C t) := by
  apply (linearZ C t).injective
  rw [integralBaseIso, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact ((integralCechPull_comparison (C := C) g hg t).2 x).symm

/-- After tensoring over the map of coefficient rings. -/
def holBaseIso (s : S) (t : Y) [Algebra (AnalyticStalk E s) (AnalyticStalk F t)] :
    AnalyticStalk F t ⊗[AnalyticStalk E s] CechO E C s ≃ₗ[AnalyticStalk F t]
      CechO F C t :=
  ((linearO E C s).baseChange _ _ _ _).trans
    ((diagonalBaseChange C (AnalyticStalk E s) (AnalyticStalk F t)).trans
      (linearO F C t).symm)

theorem holBaseIso_tmul (g : Y → S) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
    (t : Y) (a : AnalyticStalk F t) (x : CechO E C (g t)) :
    letI := (pullStalk E F g hg t).toAlgebra
    holBaseIso E F C (g t) t (a ⊗ₜ[AnalyticStalk E (g t)] x) =
      a • holClass F C t (productCechPull (C := C) g hg.continuous (AddMonoidHom.id ℂ)
        (analytic_pull E F g hg) t x) := by
  letI := (pullStalk E F g hg t).toAlgebra
  apply (linearO F C t).injective
  rw [holBaseIso, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul,
    diagonalBaseChange_tmul, map_smul]
  exact congrArg (fun z => a • z) (analytic_pull_comparison E F C g hg t x).symm

/-- Naturality on the whole iterated tensor product, not just on
classes that come from the integral lattice. -/
theorem commutesCech (s : S) (t : Y) [Algebra (AnalyticStalk E s) (AnalyticStalk F t)]
    (u : AnalyticStalk F t ⊗[AnalyticStalk E s]
      (AnalyticStalk E s ⊗[ℤ] CechZ C s)) :
    holBaseIso E F C s t ((coefficientIso E C s).baseChange _ _ _ _ u) =
      coefficientIso F C t ((integralBaseIso C s t).baseChange ℤ _ _ _
        (AlgebraTensorModule.cancelBaseChange ℤ (AnalyticStalk E s)
          (AnalyticStalk F t) (AnalyticStalk F t) (CechZ C s) u)) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul a z =>
      apply (linearO F C t).injective
      rw [LinearEquiv.baseChange_tmul, holBaseIso, LinearEquiv.trans_apply,
        LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul,
        coefficientIso, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul,
        diagonalBaseChange_extension,
        AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
        coefficientIso, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul,
        integralBaseIso, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- The stalkwise form of integral scalar extension and analytic base
change. ProductOne is a germ of a Čech cocycle on a neighborhood of a
compact fiber. The two comparisons are computed before passing from
representatives to the quotient. The target has the same fiber in a
pulled-back chart. The pullback on local rings is precomposition. -/
theorem analyticChartBaseChange (g : Y → S)
    (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (t : Y) :
    letI := (pullStalk E F g hg t).toAlgebra
    ∃ (η : AnalyticStalk E (g t) ⊗[ℤ] CechZ C (g t) ≃ₗ[AnalyticStalk E (g t)] CechO E C (g t))
      (η' : AnalyticStalk F t ⊗[ℤ] CechZ C t ≃ₗ[AnalyticStalk F t] CechO F C t)
      (ι : CechZ C (g t) ≃ₗ[ℤ] CechZ C t)
      (β : AnalyticStalk F t ⊗[AnalyticStalk E (g t)] CechO E C (g t)
        ≃ₗ[AnalyticStalk F t] CechO F C t),
    (∀ a x, η (a ⊗ₜ[ℤ] x) = a • holClass E C (g t)
      (productCechPull id continuous_id (Int.castRingHom ℂ).toAddMonoidHom
        (analytic_int E S) (g t) x)) ∧
    (∀ a x, η' (a ⊗ₜ[ℤ] x) = a • holClass F C t
      (productCechPull id continuous_id (Int.castRingHom ℂ).toAddMonoidHom
        (analytic_int F Y) t x)) ∧
    (∀ x, ι x = productCechPull (C := C) g hg.continuous (AddMonoidHom.id ℤ)
      (pullsIntegerGerms g hg.continuous) t x) ∧
    (∀ a x, β (a ⊗ₜ[AnalyticStalk E (g t)] x) = a • holClass F C t
      (productCechPull g hg.continuous (AddMonoidHom.id ℂ) (analytic_pull E F g hg) t x)) ∧
    (∀ u, β (η.baseChange _ _ _ _ u) = η' (ι.baseChange ℤ _ _ _
        (AlgebraTensorModule.cancelBaseChange ℤ (AnalyticStalk E (g t))
          (AnalyticStalk F t) (AnalyticStalk F t) (CechZ C (g t)) u))) := by
  letI := (pullStalk E F g hg t).toAlgebra
  exact ⟨coefficientIso E C (g t),coefficientIso F C t,integralBaseIso C (g t) t,
    holBaseIso E F C (g t) t,coefficientIso_tmul E C (g t),coefficientIso_tmul F C t,
    integralBaseIso_apply C g hg.continuous t,holBaseIso_tmul E F C g hg t,
    commutesCech E F C (g t) t⟩


/-- Li–Sheng, integral scalar extension for R¹ and the full base change
square. This is the local Čech formulation on stalks, at an arbitrary
point and in an arbitrary topological product chart of the family.
It applies more generally to any compact regular fiber. FamilyChart.cofinal
proves cofinality for covers of the actual fiber. The chart on the fiber
product is constructed, and the pullback of a local representative and
the identification of fibers are computed below. ordinaryCechOperations
identifies the module operations with operations on common refinements.
The uses of local triviality of a proper smooth family and of the
Čech description of R¹ are the geometric framework of this formulation. -/
theorem scalarExtensionProductChart {X : Type v} [TopologicalSpace X]
    (f : X → S) (g : Y → S) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
    (t : Y) (b : FamilyChart f (g t) C) :
    letI := (pullStalk E F g hg t).toAlgebra
    let b' := b.change g hg.continuous
    (∀ z, (b'.fiber z).val.val.2 = (b.fiber z).val) ∧
    (∀ a : X → ℤ, ∀ z, b'.sectionValue (fun p => a p.val.2) z =
      b.sectionValue a (g z.1,z.2)) ∧
    (∀ a : X → ℂ, ∀ z, b'.sectionValue (fun p => a p.val.2) z =
      b.sectionValue a (g z.1,z.2)) ∧
    ∃ (η : AnalyticStalk E (g t) ⊗[ℤ] CechZ C (g t) ≃ₗ[AnalyticStalk E (g t)] CechO E C (g t))
      (η' : AnalyticStalk F t ⊗[ℤ] CechZ C t ≃ₗ[AnalyticStalk F t] CechO F C t)
      (ι : CechZ C (g t) ≃ₗ[ℤ] CechZ C t)
      (β : AnalyticStalk F t ⊗[AnalyticStalk E (g t)] CechO E C (g t)
        ≃ₗ[AnalyticStalk F t] CechO F C t),
    (∀ a x, η (a ⊗ₜ[ℤ] x) = a • holClass E C (g t)
      (productCechPull id continuous_id (Int.castRingHom ℂ).toAddMonoidHom
        (analytic_int E S) (g t) x)) ∧
    (∀ a x, η' (a ⊗ₜ[ℤ] x) = a • holClass F C t
      (productCechPull id continuous_id (Int.castRingHom ℂ).toAddMonoidHom
        (analytic_int F Y) t x)) ∧
    (∀ x, ι x = productCechPull (C := C) g hg.continuous (AddMonoidHom.id ℤ)
      (pullsIntegerGerms g hg.continuous) t x) ∧
    (∀ a x, β (a ⊗ₜ[AnalyticStalk E (g t)] x) = a • holClass F C t
      (productCechPull g hg.continuous (AddMonoidHom.id ℂ) (analytic_pull E F g hg) t x)) ∧
    (∀ u, β (η.baseChange _ _ _ _ u) = η' (ι.baseChange ℤ _ _ _
        (AlgebraTensorModule.cancelBaseChange ℤ (AnalyticStalk E (g t))
          (AnalyticStalk F t) (AnalyticStalk F t) (CechZ C (g t)) u))) := by
  exact ⟨fun _ => rfl, change_section g hg.continuous b,
    change_section g hg.continuous b, analyticChartBaseChange E F C g hg t⟩

end ComplexFiberBundle.Geometry.PeriodMaps
end
