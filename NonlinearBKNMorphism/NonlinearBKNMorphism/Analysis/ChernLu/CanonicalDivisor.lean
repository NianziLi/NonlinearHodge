import NonlinearBKNMorphism.Geometry.HodgeVariation.CanonicalExtension
import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveTensorPencil
import NonlinearBKNMorphism.Geometry.HodgeVariation.DifferentialKernel
import NonlinearBKNMorphism.Geometry.HodgeVariation.EulerSequence
import NonlinearBKNMorphism.Analysis.ChernLu.CurveJets
import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDimension

/-!
# Degree of a canonical divisor from the period genus

Multiplication by a holomorphic differential gives a morphism of
Dolbeault complexes. The quotient differential is onto and its kernel
is the direct sum of jets at the finitely many zeros. The six-term
exact sequence therefore computes their total multiplicity.

Extend finitely many prescribed local representatives by cutoffs,
and solve the Dolbeault equation simultaneously near finitely many
centres. Only germwise solvability is used in the divisor quotient.
-/

noncomputable section

open Filter Topology Set
open scoped ContDiff Classical
open NonlinearHodge.PaperGeometry.LocalDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

set_option maxHeartbeats 600000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
local notation "c" => chartAt ℂ

namespace Germs

variable (h : ComplexAtlas X) {p : ℤ}

theorem delta_congr {f g : ↥(forms X p 0)} {x : X} (he : f.val =ᶠ[𝓝 x] g.val) :
    (delta h p f).val =ᶠ[𝓝 x] (delta h p g).val := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  have hc : coeff p 0 f.val y =ᶠ[𝓝 (c y y)] coeff p 0 g.val y := by
    apply germ_lift (mem_chart_source ℂ y)
    filter_upwards [hy,(c y).open_source.eventually_mem (mem_chart_source _ _)] with z hz hs
    rw [coeff_at _ _ _ hs,coeff_at _ _ _ hs,hz]
  exact DFunLike.congr_fun (dbar_congr_germ hc) 1

theorem analytic_of_closed (f : ↥(forms X p 0)) {x : X}
    (hf : ∀ᶠ y in 𝓝 x, (delta h p f).val y = 0) :
    AnalyticAt ℂ (coeff p 0 f.val x) (c x x) := by
  have hd : ∀ᶠ z in 𝓝 (c x x), DifferentiableAt ℂ (coeff p 0 f.val x) z := by
    apply germ_lift (mem_chart_source ℂ x)
    filter_upwards [hf,(c x).open_source.eventually_mem (mem_chart_source _ _)] with y hy hs
    have he : dbar (coeff p 0 f.val x) (c x y) 1 = 0 := by
      rw [delta_at h p f x y hs,coeff_at _ _ _ hs,hy,mul_zero]
    apply differentiableAt_of_dbar_eq_zero ((smooth p 0 f x y hs).differentiableAt (by simp))
    ext v
    have hv := antiPart_smul (fderiv ℝ (coeff p 0 f.val x) (c x y)) v 1
    rw [smul_eq_mul,mul_one] at hv
    exact hv.trans (by
      rw [show antiPart (fderiv ℝ (coeff p 0 f.val x) (c x y)) 1 = 0 from he,smul_zero]
      rfl)
  exact DifferentiableOn.analyticAt (s := {z | DifferentiableAt ℂ (coeff p 0 f.val x) z})
    (fun _ hz => DifferentiableAt.differentiableWithinAt hz) hd

theorem closed_of_analytic (f : ↥(forms X p 0)) {x : X}
    (hf : AnalyticAt ℂ (coeff p 0 f.val x) (c x x)) :
    ∀ᶠ y in 𝓝 x, (delta h p f).val y = 0 := by
  have hx := mem_chart_source ℂ x
  filter_upwards [(c x).open_source.eventually_mem hx,
    ((c x).continuousAt hx).eventually hf.eventually_analyticAt] with y hy hd
  have e := delta_at h p f x y hy
  rw [dbar_eq_zero_of_differentiableAt hd.differentiableAt,coeff_at _ _ _ hy] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (zpow_ne_zero _ (change_ne h hy)) (by simp [change_ne h hy]))

variable [T2Space X]

theorem extend_finite (h : ComplexAtlas X) (Z : Finset X) (f : ↥Z → ↥(forms X p 0)) :
    ∃ g : ↥(forms X p 0), ∀ x : ↥Z, g.val =ᶠ[𝓝 x.val] (f x).val := by
  choose a ha hb using fun s : ↥Z => single_frame h 0 s.val ((Z : Set X) \ {s.val})ᶜ
    ((Z.finite_toSet.sdiff (t := {s.val})).isClosed.isOpen_compl.mem_nhds (by simp))
  refine ⟨∑ s : ↥Z, mult h p 0 (f s) (a s),?_⟩
  intro i
  have he (j : ↥Z) : ∀ᶠ y in 𝓝 i.val, j ≠ i → (a j).val y = 0 := by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · have hj' : i.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
      exact (hb j i.val (by simp [hj'])).mono fun _ h _ => h
  filter_upwards [ha i,Filter.eventually_all.mpr he] with y hy hy'
  rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · change (f i).val y * (a i).val y = _
    simp [hy,frame]
  · intro j _ hj
    change (f j).val y * (a j).val y = 0
    rw [hy' j hj,mul_zero]
  · simp

theorem local_primitive (b : ↥(forms X p 1)) (x : X) :
    ∃ a : ↥(forms X p 0), (delta h p a).val =ᶠ[𝓝 x] b.val := by
  obtain ⟨u,hu,-⟩ := single_frame h (1-p) x univ univ_mem
  obtain ⟨v,hv,-⟩ := single_frame h (p-1) x univ univ_mem
  obtain ⟨w,hw⟩ := local_potential h (mult h 1 1 b u) x
  refine ⟨mult h p 0 (gradient h w) v,?_⟩
  filter_upwards [hu,hv,hw,frame_hol h hv,(c x).open_source.eventually_mem
    (mem_chart_source ℂ x)] with y hy hy' he hz hs
  have hr := mem_chart_source ℂ y
  have hn := right_ne_zero_of_mul_eq_one (jac_inv hr hs (h y x y hr hs) (h x y y hs hr))
  change (delta h 1 (gradient h w)).val y = b.val y * u.val y at he
  rw [delta_mul h (p := p) (gradient h w) v y (by omega),hz,he,hy,hy',mul_zero,zero_add]
  unfold frame
  rw [mul_left_comm,← zpow_add₀ hn,show (p-1)+(1-p) = 0 by omega,zpow_zero,mul_one]

theorem solve_finite (Z : Finset X) (b : ↥(forms X p 1)) :
    ∃ a : ↥(forms X p 0), ∀ x : ↥Z, (delta h p a).val =ᶠ[𝓝 x.val] b.val := by
  choose f hf using fun x : ↥Z => local_primitive h b x.val
  obtain ⟨a,ha⟩ := extend_finite h Z f
  exact ⟨a,fun x => (delta_congr h (ha x)).trans (hf x)⟩

theorem prescribe (h : ComplexAtlas X) (Z : Finset X) (F : ↥Z → ℂ → ℂ) (hF : ∀ x, ContDiff ℝ ∞ (F x)) :
    ∃ a : ↥(forms X 1 0), ∀ x : ↥Z,
      coeff 1 0 a.val x.val =ᶠ[𝓝 (c x.val x.val)] F x := by
  choose u hu using fun x : ↥Z => extend_germ h x.val (hF x)
  obtain ⟨v,hv⟩ := frames_near h 1 Z.finite_toSet
  obtain ⟨a,ha⟩ := extend_finite h Z fun x => mult h 1 0 (u x) v
  refine ⟨a,fun x => ?_⟩
  have hx := mem_chart_source ℂ x.val
  apply germ_lift hx
  filter_upwards [ha x,hv _ x.property,(c x.val).open_source.eventually_mem hx,
    ((c x.val).continuousAt hx).eventually (hu x)] with y hy hy' hs he
  have hr := mem_chart_source ℂ y
  have hn := jac_inv hs hr (h x.val y y hs hr) (h y x.val y hr hs)
  change (u x).val ((c x.val).symm (c x.val y)) = _ at he
  rw [(c x.val).left_inv hs] at he
  rw [coeff_at _ _ _ hs,hy]
  change (change x.val y ^ (1:ℤ) * star (change x.val y) ^ (0 : ℤ)) *
    ((u x).val y * v.val y) = _
  rw [he,hy',zpow_one,zpow_zero,mul_one,mul_left_comm]
  unfold frame change
  rw [zpow_one,mul_comm (jac _ _ _),hn,mul_one]

end Germs

/-!
## The quotient Dolbeault complex of a canonical divisor

Choose a nonzero holomorphic differential using the period genus.
Its multiplication gives an injection of the scalar Dolbeault
complex into the canonical one. The quotient differential is onto by
solving the equation near the finitely many zeros.
-/

open DifferentialPeriod Module

/-- The orders are obtained from analytic factorizations of the local
coefficients. The finite set is the actual zero set. -/
structure CanonicalZeros (h : ComplexAtlas X) where
  α : ↥(forms X 1 0)
  hol : delta h 1 α = 0
  Z : Finset X
  zeros : ∀ x, x ∈ Z ↔ α.val x = 0
  nontrivial : ∀ x, ¬ ∀ᶠ y in 𝓝 x, α.val y = 0
  n : X → ℕ
  factor : ∀ x, ∃ F : ℂ → ℂ, AnalyticAt ℂ F (c x x) ∧ F (c x x) ≠ 0 ∧
    ∀ᶠ z in 𝓝 (c x x), coeff 1 0 α.val x z = (z - c x x) ^ n x * F z

theorem canonical_zeros [T2Space X] [CompactSpace X] (h : ComplexAtlas X)
    {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) : Nonempty (CanonicalZeros h) := by
  let _ : ConnectedSpace X := hg.1
  obtain ⟨a,b,ha,_,hi⟩ := geometricGenusOfSurfaceGenus h hg h2
  obtain ⟨x,hx⟩ := hi 1 0 (Or.inl one_ne_zero)
  have hx' : a x x ≠ 0 := by simpa using hx
  obtain ⟨w,hw,he⟩ := (ker_delta_one h (fun x => a x x)).mp ⟨a,ha,fun _ => rfl⟩
  obtain ⟨hf,hn⟩ := differentialFiniteZeros ha ⟨x,hx'⟩
  have hp (s : X) : ¬ ∀ᶠ z in 𝓝 (c s s), coeff 1 0 w.val s z = 0 := by
    intro hh
    have hs := mem_chart_source ℂ s
    apply hn s
    filter_upwards [(c s).open_source.eventually_mem hs,((c s).continuousAt hs).eventually hh]
      with y hy hz
    rw [coeff_at _ _ _ hy,he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by simp [change_ne h hy])
  choose n F hF hu hv using fun s =>
    (analytic_of_delta_zero h 1 w hw s s (mem_chart_source _ _)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
      (hp s)
  refine ⟨⟨w,hw,hf.toFinset,?_,?_,n,fun s => ⟨F s,hF s,hu s,hv s⟩⟩⟩
  · intro y
    simp [he]
  · rw [he]
    exact hn

namespace CanonicalZeros
variable {h : ComplexAtlas X} (D : CanonicalZeros h)

theorem support (x : X) (hx : D.n x ≠ 0) : x ∈ D.Z := by
  obtain ⟨u,-,-,he⟩ := D.factor x
  apply (D.zeros x).mpr
  simpa [hx] using he.self_of_nhds

/-- Multiplication by the chosen differential, in Dolbeault degree q. -/
def mul (q : ℤ) : ↥(forms X 0 q) →ₗ[ℂ] ↥(forms X 1 q) where
  toFun f := mult h 1 q D.α f
  map_add' f g := by
    apply Subtype.ext
    change D.α.val * (f.val + g.val) = D.α.val * f.val + D.α.val * g.val
    rw [mul_add]
  map_smul' t f := by
    apply Subtype.ext
    change D.α.val * (t • f.val) = t • (D.α.val * f.val)
    rw [mul_smul_comm]

theorem inj (q : ℤ) : Function.Injective (D.mul q) := by
  apply (LinearMap.ker_eq_bot (f := D.mul q)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  apply Subtype.ext
  funext x
  change f.val x = 0
  by_contra hx
  have he : coeff 0 q f.val x (c x x) ≠ 0 := by simpa using hx
  have ht := mem_chart_source ℂ x
  apply D.nontrivial x
  filter_upwards [(c x).open_source.eventually_mem ht,((c x).continuousAt ht).eventually
    ((smooth _ _ f x x ht).continuousAt.eventually_ne he)] with y hy hn
  have hfy : f.val y ≠ 0 := fun hz => hn (by rw [coeff_at _ _ _ hy,hz,mul_zero])
  exact (mul_eq_zero.mp (show D.α.val y * f.val y = 0 from
    congrFun (congrArg Subtype.val hf) y)).resolve_right hfy

theorem range_of_zero {q : ℤ} (f : ↥(forms X 1 q))
    (hf : ∀ x : ↥D.Z, ∀ᶠ y in 𝓝 x.val, f.val y = 0) :
    f ∈ LinearMap.range (D.mul q) := by
  have hz (x : X) (hx : D.α.val x = 0) := hf ⟨x,(D.zeros x).mpr hx⟩
  refine ⟨⟨_,div_mem h (by decide : (0 : ℤ) = 1 - 1) f D.α hz⟩,?_⟩
  apply Subtype.ext
  funext x
  change D.α.val x * (f.val x / D.α.val x) = f.val x
  by_cases ha : D.α.val x = 0
  · rw [ha,zero_mul,(hz x ha).self_of_nhds]
  exact mul_div_cancel₀ _ ha

theorem commute : (D.mul 1).comp (delta h 0) = (delta h 1).comp (D.mul 0) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change D.α.val x * (delta h 0 f).val x = (delta h 1 (mult h 1 0 D.α f)).val x
  rw [delta_mul h (p := 1) D.α f x (by decide),D.hol]
  simp

abbrev Q (q : ℤ) := Coker (D.mul q)

def dQ : D.Q 0 →ₗ[ℂ] D.Q 1 := qmap D.commute.symm

theorem dQ_apply (f : ↥(forms X 1 0)) :
    D.dQ ((D.mul 0).range.mkQ f) = (D.mul 1).range.mkQ (delta h 1 f) := rfl

theorem onto [T2Space X] : Function.Surjective D.dQ := by
  intro y
  obtain ⟨b,rfl⟩ := (D.mul 1).range.mkQ_surjective y
  obtain ⟨a,ha⟩ := Germs.solve_finite h D.Z b
  refine ⟨(D.mul 0).range.mkQ a,?_⟩
  rw [D.dQ_apply,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  apply D.range_of_zero
  intro x
  filter_upwards [ha x] with z hz
  exact sub_eq_zero.mpr hz

end CanonicalZeros

/-!
## The local algebra of the canonical divisor

A section whose local coefficients are divisible by the proper powers
of the local coordinates is globally divisible by the differential.
Arbitrary finite jets can be realized by one smooth section of K which
is holomorphic near the divisor.
-/

namespace CanonicalZeros
variable {h : ComplexAtlas X} (D : CanonicalZeros h)

theorem range_of_factor [T2Space X] (f : ↥(forms X 1 0))
    (hf : ∀ x : ↥D.Z, ∃ F : ℂ → ℂ, AnalyticAt ℂ F (c x.val x.val) ∧
      ∀ᶠ z in 𝓝 (c x.val x.val), coeff 1 0 f.val x.val z =
        (z - c x.val x.val) ^ D.n x.val * F z) :
    f ∈ LinearMap.range (D.mul 0) := by
  have loc (x : ↥D.Z) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (c x.val x.val) ∧
      ∀ᶠ y in 𝓝 x.val, f.val y = D.α.val y * g (c x.val y) := by
    obtain ⟨F,hF,he⟩ := hf x
    obtain ⟨u,hu,h₀,hd⟩ := D.factor x.val
    have hx := mem_chart_source ℂ x.val
    refine ⟨fun z => F z / u z,hF.div hu h₀,?_⟩
    filter_upwards [(c x.val).open_source.eventually_mem hx,((c x.val).continuousAt hx).eventually he,
      ((c x.val).continuousAt hx).eventually hd,
      ((c x.val).continuousAt hx).eventually (hu.continuousAt.eventually_ne h₀)] with y hy hfy hdy hny
    apply mul_left_cancel₀ (show change x.val y ^ (1:ℤ) * star (change x.val y) ^ (0:ℤ) ≠ 0 by
      simp [change_ne h hy])
    rw [← mul_assoc,← coeff_at _ _ _ hy,← coeff_at _ _ _ hy,hfy,hdy]
    field_simp
  choose g hg he using loc
  let t (y : X) := if hy : y ∈ D.Z then g ⟨y,hy⟩ (c y y) else f.val y / D.α.val y
  have ht : t ∈ forms X 0 0 := by
    apply smooth00_mem h
    intro x
    have hx := mem_chart_source ℂ x
    by_cases hz : x ∈ D.Z
    · let i : ↥D.Z := ⟨x,hz⟩
      apply ((hg i).contDiffAt.restrict_scalars ℝ).congr_of_eventuallyEq
      apply germ_lift hx
      have hs : ∀ᶠ y in 𝓝 x, y ∉ (D.Z : Set X) \ {x} :=
        (D.Z.finite_toSet.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [(c x).open_source.eventually_mem hx,he i,hs] with y hy hfy hny
      rw [Function.comp_apply,(c x).left_inv hy]
      unfold t
      split_ifs with hzy
      · have hxy : y = x := Classical.byContradiction fun h' => hny ⟨hzy,h'⟩
        subst y
        rfl
      · have h₀ : D.α.val y ≠ 0 := fun h' => hzy ((D.zeros y).mpr h')
        rw [hfy,mul_div_cancel_left₀ _ h₀]
    · have h₀ : D.α.val x ≠ 0 := fun h' => hz ((D.zeros x).mpr h')
      have hn : coeff 1 0 D.α.val x (c x x) ≠ 0 := by simpa using h₀
      apply ((smooth _ _ f x x hx).mul ((smooth _ _ D.α x x hx).inv hn)).congr_of_eventuallyEq
      apply germ_lift hx
      filter_upwards [(c x).open_source.eventually_mem hx,
        D.Z.finite_toSet.isClosed.isOpen_compl.eventually_mem hz] with y hy hzy
      simp only [Function.comp_apply,(c x).left_inv hy,t,dite_eq_right (show y ∉ D.Z from hzy),Pi.inv_apply,
        coeff_at _ _ _ hy,zpow_one,zpow_zero,mul_one]
      rw [← div_eq_mul_inv]
      exact (mul_div_mul_left _ _ (change_ne h hy)).symm
  refine ⟨⟨t,ht⟩,?_⟩
  apply Subtype.ext
  funext y
  change D.α.val y * t y = f.val y
  unfold t
  split_ifs with hz
  · exact (he ⟨y,hz⟩).self_of_nhds.symm
  · exact mul_div_cancel₀ _ (fun h' => hz ((D.zeros y).mpr h'))

theorem sameClass {f g : ↥(forms X 1 0)}
    (he : ∀ x : ↥D.Z, coeff 1 0 f.val x.val =ᶠ[𝓝 (c x.val x.val)] coeff 1 0 g.val x.val) :
    (D.mul 0).range.mkQ f = (D.mul 0).range.mkQ g := by
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  apply D.range_of_zero
  intro x
  have hx := mem_chart_source ℂ x.val
  filter_upwards [(c x.val).open_source.eventually_mem hx,
    ((c x.val).continuousAt hx).eventually (he x)] with y hy hfy
  rw [coeff_at _ _ _ hy,coeff_at _ _ _ hy] at hfy
  exact sub_eq_zero.mpr (mul_left_cancel₀ (by simp [change_ne h hy]) hfy)

abbrev Data := (x : ↥D.Z) → Fin (D.n x.val) → ℂ

variable [T2Space X]

theorem realizes (a : D.Data) : ∃ f : ↥(forms X 1 0), ∀ x : ↥D.Z,
    coeff 1 0 f.val x.val =ᶠ[𝓝 (c x.val x.val)] Jets.poly (c x.val x.val) (a x) :=
  Germs.prescribe h D.Z (fun x => Jets.poly (c x.val x.val) (a x)) (by
    intro x
    unfold Jets.poly
    fun_prop)

def pick (a : D.Data) := (D.realizes a).choose

theorem pick_eq (a : D.Data) (x : ↥D.Z) :
    coeff 1 0 (D.pick a).val x.val =ᶠ[𝓝 (c x.val x.val)] Jets.poly (c x.val x.val) (a x) :=
  (D.realizes a).choose_spec x

def jet : D.Data →ₗ[ℂ] ↥D.dQ.ker where
  toFun a := ⟨(D.mul 0).range.mkQ (D.pick a),by
    rw [LinearMap.mem_ker,D.dQ_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    apply D.range_of_zero
    intro x
    apply Germs.closed_of_analytic
    apply AnalyticAt.congr _ (D.pick_eq a x).symm
    unfold Jets.poly
    fun_prop⟩
  map_add' a b := by
    apply Subtype.ext
    change (D.mul 0).range.mkQ (D.pick (a+b)) =
      (D.mul 0).range.mkQ (D.pick a) + (D.mul 0).range.mkQ (D.pick b)
    rw [← map_add]
    apply D.sameClass
    intro x
    filter_upwards [D.pick_eq (a+b) x,D.pick_eq a x,D.pick_eq b x] with z h₀ h₁ h₂
    simp only [h₀,Submodule.coe_add,coeff_add,h₁,h₂]
    simp [Jets.poly,add_mul,Finset.sum_add_distrib]
  map_smul' t a := by
    apply Subtype.ext
    change (D.mul 0).range.mkQ (D.pick (t • a)) = t • (D.mul 0).range.mkQ (D.pick a)
    rw [← map_smul]
    apply D.sameClass
    intro x
    filter_upwards [D.pick_eq (t • a) x,D.pick_eq a x] with z h₀ h₁
    simp only [h₀,Submodule.coe_smul_of_tower,coeff_smul,h₁]
    simp [Jets.poly,mul_assoc,Finset.mul_sum]

end CanonicalZeros

/-!
## Degree of a canonical divisor from the period genus

The two-term Dolbeault quotient for multiplication by a holomorphic
one-form has zero cokernel and kernel the direct sum of the jets at its
zeros. The six-term exact sequence computes the sum of their lengths.
-/

namespace CanonicalZeros
variable {h : ComplexAtlas X} (D : CanonicalZeros h) [T2Space X]

theorem jet_injective : Function.Injective D.jet := by
  apply (LinearMap.ker_eq_bot (f := D.jet)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  have he : (D.mul 0).range.mkQ (D.pick a) = 0 := congrArg Subtype.val ha
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨g,hg⟩ := he
  funext x i
  obtain ⟨u,hu,-,he⟩ := D.factor x.val
  have hc : ContinuousAt (fun z => u z * coeff 0 0 g.val x.val z) (c x.val x.val) :=
    hu.continuousAt.mul (smooth _ _ g _ _ (mem_chart_source _ _)).continuousAt
  apply Jets.unique (a := a x) hc _ i
  have hx := mem_chart_source ℂ x.val
  have hm : ∀ᶠ z in 𝓝 (c x.val x.val),
      coeff 1 0 (D.pick a).val x.val z =
        coeff 1 0 D.α.val x.val z * coeff 0 0 g.val x.val z := by
    rw [← hg]
    apply germ_lift hx
    filter_upwards [(c x.val).open_source.eventually_mem hx] with y hy
    exact mul_coeff h (by decide : (1 : ℤ) = 1+0) (by decide : (0 : ℤ) = 0+0) _ _ hy
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [D.pick_eq a x,he,hm] with z h₁ h₂ h₃
  rw [← h₁,h₃,h₂,mul_assoc]

theorem jet_surjective : Function.Surjective D.jet := by
  rintro ⟨y,hy⟩
  obtain ⟨b,rfl⟩ := (D.mul 0).range.mkQ_surjective y
  rw [LinearMap.mem_ker,D.dQ_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨q,hq⟩ := hy
  obtain ⟨v,hv⟩ := Germs.solve_finite h D.Z q
  let f := b - D.mul 0 v
  have hf (x : ↥D.Z) : ∀ᶠ y in 𝓝 x.val, (delta h 1 f).val y = 0 := by
    have hp : delta h 1 (D.mul 0 v) = D.mul 1 (delta h 0 v) := DFunLike.congr_fun D.commute.symm v
    unfold f
    rw [map_sub,← hq,hp]
    filter_upwards [hv x] with z hz
    change D.α.val z * q.val z - D.α.val z * (delta h 0 v).val z = 0
    rw [hz,sub_self]
  choose a u hu he using fun x : ↥D.Z =>
    Jets.exists_poly (D.n x.val) (Germs.analytic_of_closed h f (hf x))
  have hp : f - D.pick a ∈ (D.mul 0).range := by
    apply D.range_of_factor
    intro x
    refine ⟨u x,hu x,?_⟩
    filter_upwards [he x,D.pick_eq a x] with z h₁ h₂
    have hc : coeff 1 0 (f - D.pick a).val x.val z =
        coeff 1 0 f.val x.val z - coeff 1 0 (D.pick a).val x.val z := by
      simp [coeff,mul_sub]
    rw [hc,h₁,h₂,add_sub_cancel_left]
  refine ⟨a,Subtype.ext ?_⟩
  change (D.mul 0).range.mkQ (D.pick a) = (D.mul 0).range.mkQ b
  symm
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have e : b - D.pick a = f - D.pick a + D.mul 0 v := by unfold f; abel
  rw [e]
  exact (D.mul 0).range.add_mem hp ⟨v,rfl⟩

theorem kernel_dimension : FiniteDimensional ℂ ↥D.dQ.ker ∧
    finrank ℂ ↥D.dQ.ker = ∑ x ∈ D.Z, D.n x := by
  let e := LinearEquiv.ofBijective D.jet ⟨D.jet_injective,D.jet_surjective⟩
  refine ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective,?_⟩
  rw [← e.finrank_eq]
  unfold Data
  rw [finrank_pi_fintype]
  simp only [finrank_pi,Fintype.card_fin]
  exact Finset.sum_attach D.Z D.n

theorem zero_cokernel : Subsingleton (Coker D.dQ) := by
  have ht : ∀ x : Coker D.dQ, x = 0 := by
    intro x
    obtain ⟨b,rfl⟩ := D.dQ.range.mkQ_surjective x
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact D.onto b
  exact ⟨fun x y => (ht x).trans (ht y).symm⟩

theorem degree [CompactSpace X] {g : ℕ} (hg : HasGenus X g) :
    (∑ x ∈ D.Z, D.n x) + 2 = 2 * g := by
  let _ : ConnectedSpace X := hg.1
  obtain ⟨hs,hs'⟩ := ker_scalar h
  obtain ⟨ht,ht'⟩ := kernel_one_rank h hg
  obtain ⟨ha,ha'⟩ := coker_zero_rank h hg
  obtain ⟨hb,hb'⟩ := canonical_dimension h
  obtain ⟨hc,hc'⟩ := D.kernel_dimension
  have := D.zero_cokernel
  have h₀ : finrank ℂ (Coker D.dQ) = 0 := finrank_zero_of_subsingleton
  have he := euler_add (delta h 0) (delta h 1) D.dQ (D.mul 0) (D.mul 0).range.mkQ
    (D.mul 1) (D.mul 1).range.mkQ (D.inj 0) (D.mul 0).range.mkQ_surjective
    (D.inj 1) (D.mul 1).range.mkQ_surjective
    (D.mul 0).exact_map_mkQ_range (D.mul 1).exact_map_mkQ_range D.commute rfl
  change finrank ℂ (Coker (delta h 0)) = g at ha'
  change finrank ℂ (Coker (delta h 1)) = 1 at hb'
  rw [hs',ht',ha',hb',hc',h₀] at he
  omega

end CanonicalZeros

theorem canonical_divisor [T2Space X] [CompactSpace X] (h : ComplexAtlas X)
    {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) :
    ∃ (α : ↥(forms X 1 0)) (Z : Finset X) (n : X → ℕ), delta h 1 α = 0 ∧
      (∀ x, n x ≠ 0 → x ∈ Z) ∧ (∑ x ∈ Z, n x) + 2 = 2 * g ∧
      ∀ x, ∃ F : ℂ → ℂ, AnalyticAt ℂ F (c x x) ∧ F (c x x) ≠ 0 ∧
        ∀ᶠ z in 𝓝 (c x x), coeff 1 0 α.val x z = (z - c x x)^n x * F z := by
  obtain ⟨D⟩ := canonical_zeros h hg h2
  exact ⟨D.α,D.Z,D.n,D.hol,D.support,D.degree hg,D.factor⟩

end NonlinearBKNMorphism.ChernLu.Normal.Curve
