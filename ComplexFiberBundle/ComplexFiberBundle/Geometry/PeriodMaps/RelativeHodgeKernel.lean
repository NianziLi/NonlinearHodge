import ComplexFiberBundle.Geometry.PeriodMaps.ActualDirectImageMap
import Mathlib.LinearAlgebra.Isomorphisms
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeDifferentials
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeConnectingPull
import ComplexFiberBundle.Geometry.ComplexBundles.SubmersionFibers
import Mathlib.Geometry.Manifold.Complex

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open LocalSheaf
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]

/-- The actual stalk of the first direct image of the structure sheaf. -/
def oxGerm (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (s : S) :=
  ContinuousGerm hf.continuous (oxCoeff D X) s

namespace oxGerm
variable {E D} {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {s : S}

/-- A full family of representatives, valid on some neighborhood. -/
def Has (x : oxGerm E D hf s) (u : X → X → ℂ) : Prop :=
  ∃ (U : Opens S) (hs : s ∈ U) (p : Code (oxCoeff D X) (preOpen hf.continuous U)),
    x = openGerm hf.continuous _ U (clQ p) hs ∧ p.rep = u

lemma has (x : oxGerm E D hf s) : ∃ u, Has x u := by
  refine Quot.inductionOn x ?_
  rintro ⟨U,hs,a⟩
  refine Quot.inductionOn a ?_
  intro p
  exact ⟨p.rep,U,hs,p,rfl,rfl⟩

lemma Has.eq {x y : oxGerm E D hf s} {u v : X → X → ℂ}
    (hx : Has x u) (hy : Has y v) (e : u = v) : x = y := by
  obtain ⟨U,hU,p,rfl,rfl⟩ := hx
  obtain ⟨V,hV,q,rfl,rfl⟩ := hy
  apply (openGerms_equal hf.continuous _ _ _ _).mpr
  refine ⟨U ⊓ V,⟨hU,hV⟩,inf_le_left,inf_le_right,?_⟩
  exact congrArg clQ (by cases p; cases q; cases e; rfl)

lemma mult {a : S → ℂ} {x : X} {u : X → ℂ} (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
    (ha : analyticGerms E (f x) (↑a)) (hu : u ∈ oxCoeff D X x) :
    (a ∘ f) * u ∈ oxCoeff D X x := by
  have ha' := hf.continuous.continuousAt.eventually ((analyticGerms_iff E (f x) a).mp ha)
  change ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ u y at hu
  exact (ha'.and hu).mono fun y hy => (hy.1.comp y (hf y)).mul hy.2

lemma mix_mem (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
    (x : X) {a d : S → ℂ} {u v : X → ℂ}
    (ha : analyticGerms E (f x) (↑a)) (hd : analyticGerms E (f x) (↑d))
    (hu : u ∈ oxCoeff D X x) (hv : v ∈ oxCoeff D X x) :
    mixFn f a d u v ∈ oxCoeff D X x :=
  (oxCoeff D X x).add_mem (mult hf ha hu) (mult hf hd hv)

def mixCode (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) {U : Opens S} (a d : S → ℂ)
    (ha : ∀ t ∈ U, analyticGerms E t (↑a)) (hd : ∀ t ∈ U, analyticGerms E t (↑d))
    (u v : Code (oxCoeff D X) (preOpen hf.continuous U)) :
    Code (oxCoeff D X) (preOpen hf.continuous U) where
  rep x := mixFn f a d (u.rep x) (v.rep x)
  lift x hx := by
    obtain ⟨w,hw⟩ := u.lift x hx
    obtain ⟨z,hz⟩ := v.lift x hx
    refine ⟨mixFn f a d w z,?_⟩
    filter_upwards [hw,hz,(preOpen hf.continuous U).isOpen.eventually_mem hx] with y hy hz hU
    rw [mixFn_sub]
    exact mix_mem hf y (ha _ hU) (hd _ hU) hy hz

/-- Scalar multiplication operates by pulling the two base germs
back by f and multiplying in the unrestricted-function resolution. -/
def Comb (m n : AnalyticStalk E s) (x y z : oxGerm E D hf s) : Prop :=
  ∃ (U : Opens S) (hs : s ∈ U) (a d : S → ℂ)
    (_hA : ∀ t ∈ U, analyticGerms E t (↑a)) (_hD : ∀ t ∈ U, analyticGerms E t (↑d))
    (p q r : Code (oxCoeff D X) (preOpen hf.continuous U)),
    m.val = ↑a ∧ n.val = ↑d ∧
    x = openGerm hf.continuous _ U (clQ p) hs ∧ y = openGerm hf.continuous _ U (clQ q) hs ∧
    z = openGerm hf.continuous _ U (clQ r) hs ∧
    ∀ u, r.rep u = mixFn f a d (p.rep u) (q.rep u)

lemma unique {m n : AnalyticStalk E s} {x y z z' : oxGerm E D hf s}
    (ha : Comb m n x y z) (hb : Comb m n x y z') : z = z' := by
  obtain ⟨U,hU,a,d,hA,hD,p,q,r,ea,ed,hx,hy,rfl,hr⟩ := ha
  obtain ⟨V,hV,a',d',_,_,p',q',r',ea',ed',hx',hy',rfl,hr'⟩ := hb
  obtain ⟨W,hw,i,j,ew⟩ := (openGerms_equal hf.continuous _ _ _ _).mp (hx.symm.trans hx')
  obtain ⟨N,hn,i',j',en⟩ := (openGerms_equal hf.continuous _ _ _ _).mp (hy.symm.trans hy')
  obtain ⟨u,hu⟩ := (eq_classes (trim (pre_le hf.continuous i) p)
    (trim (pre_le hf.continuous j) p')).mp ew
  obtain ⟨v,hv⟩ := (eq_classes (trim (pre_le hf.continuous i') q)
    (trim (pre_le hf.continuous j') q')).mp en
  have he := Germ.coe_eq.mp (ea.symm.trans ea')
  have hd := Germ.coe_eq.mp (ed.symm.trans ed')
  obtain ⟨N',hsub,ho,hs⟩ := mem_nhds_iff.mp
    ((W.isOpen.eventually_mem hw).and ((N.isOpen.eventually_mem hn).and (he.and hd)))
  let L : Opens S := ⟨N',ho⟩
  have iL : L ≤ U := fun _ h => i (hsub h).1
  have jL : L ≤ V := fun _ h => j (hsub h).1
  apply (openGerms_equal hf.continuous _ _ _ _).mpr
  refine ⟨L,hs,iL,jL,?_⟩
  apply (eq_classes (trim (pre_le hf.continuous iL) r)
    (trim (pre_le hf.continuous jL) r')).mpr
  refine ⟨mixFn f a d u v,?_⟩
  intro w hw
  change r'.rep w - r.rep w - mixFn f a d u v ∈ oxCoeff D X w
  rw [hr',hr,oxCoeff_iff]
  have e : mixFn f a' d' (p'.rep w) (q'.rep w) =ᶠ[𝓝 w]
      mixFn f a d (p'.rep w) (q'.rep w) := by
    filter_upwards [(preOpen hf.continuous L).isOpen.eventually_mem hw] with x hx
    have hx' := (hsub (show f x ∈ N' from hx)).2.2
    unfold mixFn
    rw [hx'.1,hx'.2]
  have h1 := hu w (hsub (show f w ∈ N' from hw)).1
  have h2 := hv w (hsub (show f w ∈ N' from hw)).2.1
  have H := mix_mem hf w (hA _ (iL hw)) (hD _ (iL hw)) h1 h2
  change mixFn f a d (p'.rep w - p.rep w - u) (q'.rep w - q.rep w - v)
    ∈ oxCoeff D X w at H
  rw [← mixFn_sub,← mixFn_sub,oxCoeff_iff] at H
  rw [Germ.coe_eq.mpr ((e.sub Filter.EventuallyEq.rfl).sub Filter.EventuallyEq.rfl)]
  exact H

lemma make {m n : AnalyticStalk E s} {x y : oxGerm E D hf s}
    {a d : S → ℂ} (ea : m.val = ↑a) (ed : n.val = ↑d)
    {u v : X → X → ℂ} (hx : Has x u) (hy : Has y v) :
    ∃ z, Comb m n x y z ∧ Has z (fun i => mixFn f a d (u i) (v i)) := by
  obtain ⟨U,hu,p,ex,rfl⟩ := hx
  obtain ⟨V,hv,q,ey,rfl⟩ := hy
  have ha := analytic_local E s (f := a) (ea ▸ m.property)
  have hd := analytic_local E s (f := d) (ed ▸ n.property)
  obtain ⟨N,hN,ho,hs⟩ := mem_nhds_iff.mp ((U.isOpen.eventually_mem hu).and
    ((V.isOpen.eventually_mem hv).and (ha.and hd)))
  let W : Opens S := ⟨N,ho⟩
  have i : W ≤ U := fun _ h => (hN h).1
  have j : W ≤ V := fun _ h => (hN h).2.1
  let p' := trim (pre_le hf.continuous i) p
  let q' := trim (pre_le hf.continuous j) q
  let r := mixCode hf a d (U := W) (fun _ h => (hN h).2.2.1) (fun _ h => (hN h).2.2.2) p' q'
  refine ⟨_,⟨W,hs,a,d,?_,?_,p',q',r,ea,ed,?_,?_,rfl,fun _ => rfl⟩,W,hs,r,rfl,rfl⟩
  · exact fun _ h => (hN h).2.2.1
  · exact fun _ h => (hN h).2.2.2
  · exact ex.trans (Quot.sound ⟨i,rfl⟩)
  · exact ey.trans (Quot.sound ⟨j,rfl⟩)

lemma scalar (m : AnalyticStalk E s) : ∃ a : S → ℂ, m.val = ↑a := by
  obtain ⟨a,ha,_⟩ := m.property
  exact ⟨a,ha.symm⟩

lemma exists_comb (m n : AnalyticStalk E s) (x y : oxGerm E D hf s) :
    ∃ z, Comb m n x y z := by
  obtain ⟨u,hu⟩ := has x
  obtain ⟨v,hv⟩ := has y
  obtain ⟨a,ea⟩ := scalar m
  obtain ⟨d,ed⟩ := scalar n
  obtain ⟨z,hz,_⟩ := make ea ed hu hv
  exact ⟨z,hz⟩

def mix (m n : AnalyticStalk E s) (x y : oxGerm E D hf s) : oxGerm E D hf s :=
  (exists_comb m n x y).choose

lemma Has.mixRep {m n : AnalyticStalk E s} {x y : oxGerm E D hf s}
    {u v : X → X → ℂ} (hx : Has x u) (hy : Has y v)
    {a d : S → ℂ} (ea : m.val = ↑a) (ed : n.val = ↑d) :
    Has (mix m n x y) (fun i => mixFn f a d (u i) (v i)) := by
  obtain ⟨z,hz,h⟩ := make ea ed hx hy
  have e : z = mix m n x y := unique hz (exists_comb m n x y).choose_spec
  exact e ▸ h

instance : Zero (oxGerm E D hf s) :=
  ⟨openGerm hf.continuous _ ⊤ (clQ (unrestricted (oxCoeff D X) _ 0))
    (show s ∈ (⊤ : Opens S) from trivial)⟩
instance : Add (oxGerm E D hf s) := ⟨mix 1 1⟩
instance : Neg (oxGerm E D hf s) := ⟨fun x => mix (-1) 0 x x⟩
instance : SMul (AnalyticStalk E s) (oxGerm E D hf s) := ⟨fun m x => mix m 0 x x⟩

lemma has_zero : Has (0 : oxGerm E D hf s) 0 :=
  ⟨⊤,trivial,unrestricted (oxCoeff D X) _ 0,rfl,rfl⟩

variable {x y : oxGerm E D hf s} {u v : X → X → ℂ}
lemma Has.add (h : Has x u) (k : Has y v) : Has (x+y) (u+v) := by
  have e : (1 : AnalyticStalk E s).val = ↑(1 : S → ℂ) := rfl
  convert h.mixRep k e e using 1
  funext i j
  simp [mixFn]

lemma Has.neg (h : Has x u) : Has (-x) (-u) := by
  have e : (-1 : AnalyticStalk E s).val = ↑(-1 : S → ℂ) := rfl
  have z : (0 : AnalyticStalk E s).val = ↑(0 : S → ℂ) := rfl
  convert h.mixRep h e z using 1
  funext i j
  simp [mixFn]

lemma Has.smul (h : Has x u) {m : AnalyticStalk E s} {a : S → ℂ} (e : m.val = ↑a) :
    Has (m • x) (fun i j => a (f j) * u i j) := by
  have z : (0 : AnalyticStalk E s).val = ↑(0 : S → ℂ) := rfl
  convert h.mixRep h e z using 1
  funext i j
  simp [mixFn]

instance : AddCommGroup (oxGerm E D hf s) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    obtain ⟨u,h⟩ := has x
    obtain ⟨v,k⟩ := has y
    obtain ⟨w,l⟩ := has z
    exact ((h.add k).add l).eq (h.add (k.add l)) (add_assoc _ _ _)
  add_comm x y := by
    obtain ⟨u,h⟩ := has x
    obtain ⟨v,k⟩ := has y
    exact (h.add k).eq (k.add h) (add_comm _ _)
  zero_add x := by
    obtain ⟨u,h⟩ := has x
    exact (has_zero.add h).eq h (zero_add _)
  add_zero x := by
    obtain ⟨u,h⟩ := has x
    exact (h.add has_zero).eq h (add_zero _)
  neg_add_cancel x := by
    obtain ⟨u,h⟩ := has x
    exact (h.neg.add h).eq has_zero (neg_add_cancel _)

instance : Module (AnalyticStalk E s) (oxGerm E D hf s) where
  one_smul x := by
    obtain ⟨u,h⟩ := has x
    have e : (1 : AnalyticStalk E s).val = ↑(1 : S → ℂ) := rfl
    exact (h.smul e).eq h (by funext i j; simp)
  mul_smul m n x := by
    obtain ⟨u,h⟩ := has x
    obtain ⟨a,ea⟩ := scalar m
    obtain ⟨b,eb⟩ := scalar n
    have e : (m*n).val = ↑(a*b) := congrArg₂ (· * ·) ea eb
    exact (h.smul e).eq ((h.smul eb).smul ea) (by funext i j; simp [mul_assoc])
  smul_zero m := by
    obtain ⟨a,ea⟩ := scalar m
    exact (has_zero.smul ea).eq has_zero (by funext i j; simp)
  zero_smul x := by
    obtain ⟨u,h⟩ := has x
    have e : (0 : AnalyticStalk E s).val = ↑(0 : S → ℂ) := rfl
    exact (h.smul e).eq has_zero (by funext i j; simp)
  smul_add m x y := by
    obtain ⟨u,h⟩ := has x
    obtain ⟨v,k⟩ := has y
    obtain ⟨a,ea⟩ := scalar m
    exact ((h.add k).smul ea).eq ((h.smul ea).add (k.smul ea))
      (by funext i j; simp [mul_add])
  add_smul m n x := by
    obtain ⟨u,h⟩ := has x
    obtain ⟨a,ea⟩ := scalar m
    obtain ⟨b,eb⟩ := scalar n
    have e : (m+n).val = ↑(a+b) := congrArg₂ (· + ·) ea eb
    exact (h.smul e).eq ((h.smul ea).add (h.smul eb))
      (by funext i j; simp [add_mul])

theorem Comb.value {m n : AnalyticStalk E s} {z : oxGerm E D hf s}
    (hc : Comb m n x y z) : z = m • x + n • y := by
  obtain ⟨U,hs,a,d,_,_,p,q,r,ea,ed,hx,hy,hz,hr⟩ := hc
  have h : Has x p.rep := ⟨U,hs,p,hx,rfl⟩
  have k : Has y q.rep := ⟨U,hs,q,hy,rfl⟩
  have l : Has z r.rep := ⟨U,hs,r,hz,rfl⟩
  exact l.eq ((h.smul ea).add (k.smul ed)) (funext hr)

end oxGerm

variable (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)

/-- This predicate uses the sheafification of the first cohomology presheaf. -/
def oxReg : Reg (oxGerm E D hf) := fun s x =>
  ∃ (U : Opens S) (_ : s ∈ U) (a : HOne (oxCoeff D X) (preOpen hf.continuous U)),
    ∀ t (ht : t ∈ U), x t = openGerm hf.continuous _ U a ht

theorem ox_zero (U : Opens S) {s : S} (hs : s ∈ U) :
    (0 : oxGerm E D hf s) =
      openGerm hf.continuous _ U (clQ (unrestricted (oxCoeff D X) _ 0)) hs :=
  Quot.sound ⟨le_top,rfl⟩

theorem ox_mix (s : S) {m n : ∀ t, AnalyticStalk E t} {x y : ∀ t, oxGerm E D hf t}
    (ha : OReg E s m) (hd : OReg E s n)
    (hx : oxReg E D hf s x) (hy : oxReg E D hf s y) :
    oxReg E D hf s (fun t => m t • x t + n t • y t) := by
  obtain ⟨a,ea⟩ := ha
  obtain ⟨d,ed⟩ := hd
  obtain ⟨U,hU,p,ep⟩ := hx
  obtain ⟨V,hV,q,eq⟩ := hy
  obtain ⟨W,hW,ho,hs⟩ := mem_nhds_iff.mp ((U.isOpen.eventually_mem hU).and
    ((V.isOpen.eventually_mem hV).and (ea.and ed)))
  let L : Opens S := ⟨W,ho⟩
  have i : L ≤ U := fun _ h => (hW h).1
  have j : L ≤ V := fun _ h => (hW h).2.1
  have hma (t) (ht : t ∈ L) : (m t).val = ↑a := (hW ht).2.2.1
  have hnd (t) (ht : t ∈ L) : (n t).val = ↑d := (hW ht).2.2.2
  have hA (t) (ht : t ∈ L) : analyticGerms E t (↑a) := (hma t ht) ▸ (m t).property
  have hD (t) (ht : t ∈ L) : analyticGerms E t (↑d) := (hnd t ht) ▸ (n t).property
  obtain ⟨u,hu⟩ := Quot.exists_rep p
  obtain ⟨v,hv⟩ := Quot.exists_rep q
  subst p q
  let u' := trim (pre_le hf.continuous i) u
  let v' := trim (pre_le hf.continuous j) v
  let r := oxGerm.mixCode hf a d hA hD u' v'
  refine ⟨L,hs,clQ r,fun t ht => Eq.symm ?_⟩
  apply oxGerm.Comb.value
  exact ⟨L,ht,a,d,hA,hD,u',v',r,hma t ht,hnd t ht,
    (ep t (i ht)).trans (Quot.sound ⟨i,rfl⟩),
    (eq t (j ht)).trans (Quot.sound ⟨j,rfl⟩),rfl,fun _ => rfl⟩

theorem module_ox : ModuleReg (OReg E) (oxReg E D hf) where
  zero s := ⟨⊤,trivial,clQ (unrestricted (oxCoeff D X) _ 0),fun _ _ => rfl⟩
  add s _ _ hx hy := by
    simpa only [one_smul] using ox_mix E D hf s (O_one E s) (O_one E s) hx hy
  neg s _ hx := by
    simpa only [neg_smul,one_smul,zero_smul,add_zero] using
      ox_mix E D hf s ((ring_O E).neg s _ (O_one E s)) (O_zero E s) hx hx
  smul s _ _ ha hx := by
    simpa only [zero_smul,add_zero] using ox_mix E D hf s ha (O_zero E s) hx hx

theorem good_ox : Good (oxReg E D hf) where
  congr := by
    rintro s x y e ⟨U,hs,a,hx⟩
    obtain ⟨W,hw,ho,h⟩ := mem_nhds_iff.mp (e.and (U.isOpen.eventually_mem hs))
    let V : Opens S := ⟨W,ho⟩
    have i : V ≤ U := fun _ ht => (hw ht).2
    refine ⟨V,h,resH (pre_le hf.continuous i) a,fun t ht => ?_⟩
    exact (hw ht).1.symm.trans ((hx t (i ht)).trans (Quot.sound ⟨i,rfl⟩))
  nearby := by
    rintro s x ⟨U,hs,a,hx⟩
    exact (U.isOpen.eventually_mem hs).mono fun _ ht => ⟨U,ht,a,hx⟩
  full := by
    classical
    intro s e
    change ContinuousGerm hf.continuous (oxCoeff D X) s at e
    refine Quot.inductionOn e ?_
    rintro ⟨U,hs,a⟩
    let x : ∀ t, oxGerm E D hf t :=
      fun t => if ht : t ∈ U then openGerm hf.continuous _ U a ht else 0
    have hx : ∀ t (ht : t ∈ U), x t = openGerm hf.continuous _ U a ht :=
      fun t ht => dite_eq_left ht
    exact ⟨x,⟨U,hs,a,hx⟩,hx s hs⟩
  separated := by
    rintro s x y ⟨U,hs,a,hx⟩ ⟨V,hv,b,hy⟩ h
    obtain ⟨W,hw,i,j,e⟩ := (openGerms_equal hf.continuous a b hs hv).mp
      ((hx s hs).symm.trans (h.trans (hy s hv)))
    filter_upwards [W.isOpen.eventually_mem hw] with t ht
    exact (hx t (i ht)).trans (((openGerms_equal hf.continuous a b (i ht) (j ht)).mpr
      ⟨W,ht,i,j,e⟩).trans (hy t (j ht)).symm)

def oxSections (V : Opens S) :
    Sections (oxReg E D hf) V ≃ continuousSections hf.continuous (oxCoeff D X) V where
  toFun x := by
    refine ⟨x.val,?_⟩
    intro s
    obtain ⟨v,⟨U,hs,a,hv⟩,e⟩ := x.property s
    obtain ⟨W,hw,ho,h⟩ := mem_nhds_iff.mp (e.and (U.isOpen.eventually_mem hs))
    let N : Opens S := ⟨W,ho⟩
    have i : N ≤ U := fun _ ht => (hw ht).2
    refine ⟨N,h,resH (pre_le hf.continuous i) a,fun t ht => ?_⟩
    exact ((hw ht).1 t.property).trans ((hv t.val (i ht)).trans (Quot.sound ⟨i,rfl⟩))
  invFun y := by
    classical
    refine ⟨y.val,?_⟩
    intro s
    obtain ⟨U,hs,a,hy⟩ := y.property s
    let x : ∀ t, oxGerm E D hf t :=
      fun t => if ht : t ∈ U then openGerm hf.continuous _ U a ht else 0
    have hx : ∀ t (ht : t ∈ U), x t = openGerm hf.continuous _ U a ht :=
      fun t ht => dite_eq_left ht
    refine ⟨x,⟨U,hs,a,hx⟩,?_⟩
    filter_upwards [U.isOpen.eventually_mem hs] with t ht
    exact fun h => (hy ⟨t,h⟩ ht).trans (hx t ht).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem oxSections_restrict {U V : Opens S} (i : U ≤ V)
    (x : Sections (oxReg E D hf) V) :
    oxSections E D hf U (restrict i x) =
      continuousRes hf.continuous i (oxSections E D hf V x) := rfl


variable (p : Products f)

def mapToOx (s : S) : holomorphic E p s → oxGerm E D hf s :=
  (analyticToOx E D hf).mapGerm p.cont s

theorem analyticToOx_mix (s : S) (m n : AnalyticStalk E s) (x y : holomorphic E p s) :
    let g := mapToOx E D hf p s
    g (m • x + n • y) = m • g x + n • g y := by
  let k := analyticToOx E D hf
  intro g
  obtain ⟨U,hs,a,d,ha,hd,u,v,w,ea,ed,hx,hy,hz,e⟩ :=
    (mixed_actual p (analytic_local E) (analyticCoordinates E) analytic_ring s m n x y _).mpr rfl
  apply oxGerm.Comb.value
  refine ⟨U,hs,a,d,ha,hd,k.mapCode u,k.mapCode v,k.mapCode w,ea,ed,
    congrArg g hx,congrArg g hy,congrArg g hz,?_⟩
  intro j
  exact e j

/-- The analytic coefficient morphism on stalks is linear for the
original scalar action on the source, transported through fiber coordinates. -/
def analyticToOxLinear (s : S) : holomorphic E p s →ₗ[AnalyticStalk E s] oxGerm E D hf s where
  toFun := mapToOx E D hf p s
  map_add' x y := by
    simpa only [one_smul] using analyticToOx_mix E D hf p s 1 1 x y
  map_smul' m x := by
    change mapToOx E D hf p s (m • x) = m • mapToOx E D hf p s x
    simpa only [zero_smul,add_zero] using analyticToOx_mix E D hf p s m 0 x x

theorem analyticToOx_regular (s : S) (x : ∀ t, holomorphic E p t) (hx : HReg E p s x) :
    oxReg E D hf s (fun t => analyticToOxLinear E D hf p t (x t)) := by
  obtain ⟨U,hs,a,ha⟩ := hx
  exact ⟨U,hs,(analyticToOx E D hf).mapHOne _ a,fun t ht =>
    congrArg (analyticToOxLinear E D hf p t) (ha t ht)⟩

def analyticToOxSections (V : Opens S) :
    (module_H E p).sectionModule (ring_O E) V →ₗ[(ring_O E).sectionRing V]
      (module_ox E D hf).sectionModule (ring_O E) V where
  toFun x := ⟨fun t => analyticToOxLinear E D hf p t.val (x.val t),by
    intro t
    obtain ⟨v,hv,e⟩ := x.property t
    refine ⟨_,analyticToOx_regular E D hf p t.val v hv,?_⟩
    filter_upwards [e] with y hy using fun i => congrArg (analyticToOxLinear E D hf p y) (hy i)⟩
  map_add' a b := Subtype.ext (funext fun x =>
    (analyticToOxLinear E D hf p x.val).map_add (a.val x) (b.val x))
  map_smul' r a := Subtype.ext (funext fun x =>
    (analyticToOxLinear E D hf p x.val).map_smul (r.val x) (a.val x))

theorem analyticToOxSections_apply (V : Opens S)
    (a : (module_H E p).sectionModule (ring_O E) V) :
    oxSections E D hf V (analyticToOxSections E D hf p V a) =
      (analyticToOx E D hf).mapSections hf.continuous V
        (imageSections p (analytic_local E) (analyticCoordinates E) V a) := rfl

theorem oxSections_zero (V : Opens S) :
    oxSections E D hf V (0 : (module_ox E D hf).sectionModule (ring_O E) V) =
      continuousEta hf.continuous (oxCoeff D X) V (clQ (unrestricted (oxCoeff D X) _ 0)) :=
  Subtype.ext (funext fun t => ox_zero E D hf V t.property)

def mapIntToOx (s : S) : lattice p s → oxGerm E D hf s :=
  (integerToOx D p.cont).mapGerm p.cont s

/-- The scalar extension followed by the analytic coefficient map
acts on every pure tensor by the genuine integral inclusion. -/
theorem analyticToOxLinear_tmul (s : S) (a : AnalyticStalk E s) (x : lattice p s) :
    analyticToOxLinear E D hf p s (scalarMap E p s (a ⊗ₜ[ℤ] x)) =
      a • mapIntToOx E D hf p s x := by
  rw [scalarMap_tmul,map_smul]
  have hc := scalarMap_integerToOx E D p hf s x
  rw [scalarMap_tmul,one_smul] at hc
  exact congrArg (fun z : oxGerm E D hf s => a • z) hc

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct ContDiff
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable (D E : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X S : Type} [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℂ,D) 1 X]
  [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S]
  {f : X → S} (family : SmoothProjectiveCurves f)
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

open NonlinearHodge.PaperGeometry.AdaptedFrames

include family hf surj in
/-- A holomorphic function on the preimage of an open set is locally
constant on every fiber. This does not use connectedness of the fibers. -/
theorem constant_on_fiber (U : Opens S) (v : X → ℂ)
    (hv : ∀ x, f x ∈ U → MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) v x)
    (x : X) (hx : f x ∈ U) :
    ∀ᶠ y in 𝓝 x, f y = f x → v y = v x := by
  let V := ULift.{0} (Fin (Module.finrank ℂ D - Module.finrank ℂ E)) → ℂ
  obtain ⟨U₀,k,_,h⟩ := holomorphic_submersion_fibers (hf.mdifferentiable (by simp)) surj
  let _ := k.fiberChartedSpace (f x)
  let _ : IsManifold 𝓘(ℂ,V) ∞ (Atlas.Fiber f (f x)) := (h (f x)).1
  let _ : CompactSpace (Atlas.Fiber f (f x)) := (CompactFamilyCharts.compact_regular family (f x)).1
  have ha : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,ℂ) (fun y : Atlas.Fiber f (f x) => v y.val) := by
    intro y
    have hy : f y.val ∈ U := by rw [show f y.val = f x from y.property]; exact hx
    exact (hv y.val hy).comp y ((h (f x)).2.1 y)
  let a : ↥{y | f y = f x} := ⟨x,rfl⟩
  have hl : ∀ᶠ y in 𝓝[{y | f y = f x}] x, v y = v x :=
    (eventually_nhds_subtype_iff _ a (fun y => v y = v x)).mp
      (ha.isLocallyConstant.eventually_eq a)
  exact eventually_nhdsWithin_iff.mp hl

open RelativeDifferential LocalSheaf

include family surj dim in
theorem saturated_basic :
    LocalPrimitives.Saturated hf.continuous (basic E f) (oxCoeff D X) := by
  intro U v hv x hx
  apply RelativeCurve.invCoeff_of_fiberwise D E hf (surj x) dim (hv x hx)
  have h (z : X) (hz : f z ∈ U) : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) v z := by
    have h' : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ v w := hv z hz
    exact h'.self_of_nhds.mdifferentiableAt (by simp)
  exact ((preOpen hf.continuous U).isOpen.eventually_mem hx).mono
    (fun y hy => constant_on_fiber D E family hf surj U v h y hy)

/-- V = O_S ⊗_ℤ R¹f_* ℤ_X on every open of S. -/
abbrev flatSections (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    (family : SmoothProjectiveCurves f) (V : Opens S) :=
  Sections (sourceReg E (productsOfCurve family)) V

def flatEquiv (V : Opens S) : flatSections E family V ≃
    continuousSections family.continuous (basic E f) V :=
  ((eta_iso E (productsOfCurve family)).sections V).trans
    (imageSections (productsOfCurve family) (analytic_local E) (analyticCoordinates E) V)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem flatEquiv_res {U V : Opens S} (i : U ≤ V) (u : flatSections E family V) :
    flatEquiv E family U (restrict i u) =
      continuousRes family.continuous i (flatEquiv E family V u) := rfl

/-- The holomorphic coefficient map is defined directly by pulling back
base coefficients to holomorphic functions on the total space. -/
def hodgeMap (V : Opens S) (u : flatSections E family V) :
    continuousSections hf.continuous (oxCoeff D X) V :=
  (analyticToOx E D hf).mapSections hf.continuous V (flatEquiv E family V u)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
  [IsManifold 𝓘(ℂ,E) 1 S] in
theorem hodgeMap_res {U V : Opens S} (i : U ≤ V) (u : flatSections E family V) :
    hodgeMap D E family hf U (restrict i u) =
      continuousRes hf.continuous i (hodgeMap D E family hf V u) := rfl

/-- Connecting map of the relative holomorphic Poincaré sequence. -/
def periods (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (V : Opens S) (w : Omega D E f (preOpen hf.continuous V)) : flatSections E family V :=
  (flatEquiv E family V).symm
    (LocalPrimitives.edge hf.continuous V ((poincare hf surj dim _).symm w))

theorem periods_res {U V : Opens S} (i : U ≤ V)
    (w : Omega D E f (preOpen hf.continuous V)) :
    periods D E family hf surj dim U (Omega.res (pre_le hf.continuous i) w) =
      restrict i (periods D E family hf surj dim V w) := by
  apply (flatEquiv E family U).injective
  rw [flatEquiv_res,periods,periods,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    poincare_res,LocalPrimitives.edge_restrict]

theorem periods_injective (V : Opens S) :
    Function.Injective (periods D E family hf surj dim V) :=
  (flatEquiv E family V).symm.injective.comp
    ((LocalPrimitives.injective_edge (analyticToOx E D hf) hf.continuous
      (saturated_basic D E family hf surj dim) V).comp (poincare hf surj dim _).symm.injective)

/-- Computation by the differences of any atlas of local primitives. -/
theorem periods_of_primitives (V : Opens S) (a : Primitives D E f (preOpen hf.continuous V)) :
    flatEquiv E family V
      (periods D E family hf surj dim V (dRel hf _ (LocalPrimitives.form a))) =
        continuousEta hf.continuous (basic E f) V (clQ a.code) := by
  rw [periods,Equiv.apply_symm_apply]
  change LocalPrimitives.edge hf.continuous V
    ((poincare hf surj dim _).symm ((poincare hf surj dim _) (LocalPrimitives.form a))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem periods_kernel (V : Opens S) (u : flatSections E family V) :
    hodgeMap D E family hf V u = LocalPrimitives.nullSection hf.continuous (oxCoeff D X) V ↔
      ∃! w : Omega D E f (preOpen hf.continuous V), periods D E family hf surj dim V w = u := by
  constructor
  · intro hu
    obtain ⟨a,ha⟩ := LocalPrimitives.image_of_kernel
      (analyticToOx E D hf) hf.continuous (saturated_basic D E family hf surj dim)
      V (flatEquiv E family V u) hu
    have he : periods D E family hf surj dim V ((poincare hf surj dim _) a) = u := by
      rw [periods,Equiv.symm_apply_apply,ha,Equiv.symm_apply_apply]
    exact ⟨_,he,fun _ hw => periods_injective D E family hf surj dim V (hw.trans he.symm)⟩
  · rintro ⟨w,rfl,_⟩
    rw [hodgeMap,periods,Equiv.apply_symm_apply]
    exact LocalPrimitives.map_edge _ _ _ _

abbrev integralSections (family : SmoothProjectiveCurves f) (V : Opens S) :=
  continuousSections family.continuous (invCoeff f integerGerms integerCoordinates) V

def unitIntegral (V : Opens S) (u : integralSections family V) : flatSections E family V :=
  (flatEquiv E family V).symm ((integerToAnalytic E f).mapSections family.continuous V u)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem unitIntegral_apply (V : Opens S) (u : integralSections family V) (s : V) :
    (unitIntegral E family V u).val s =
      (1 : AnalyticStalk E s.val) ⊗ₜ[ℤ] (show lattice (productsOfCurve family) s.val from u.val s) := by
  apply (scalarMap E (productsOfCurve family) s.val).injective
  rw [scalarMap_tmul,one_smul,← integerToAnalytic_germ]
  exact congrArg (fun v => v.val s) ((flatEquiv E family V).apply_symm_apply
    ((integerToAnalytic E f).mapSections family.continuous V u))

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
  [IsManifold 𝓘(ℂ,E) 1 S] in
theorem hodgeMap_integral (V : Opens S) (u : integralSections family V) :
    hodgeMap D E family hf V (unitIntegral E family V u) =
      (integerToOx D family.continuous).mapSections family.continuous V u := by
  rw [hodgeMap,unitIntegral,Equiv.apply_symm_apply]
  exact (integerToOx_sections E D hf V u).symm

section AnalyticSquares

variable {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
  (Z F : Type) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y] [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
  {h : Y → T} {g : T → S} {e : Y → X} (family' : SmoothProjectiveCurves h)
  (q : PullSquare f h e g)
  (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
  (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
  (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
  (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)

/-- On the flat bundle use the existing pullback of inverse-image
cohomology under extension of scalars. -/
def flatPull (V : Opens S) (u : flatSections E family V) :
    flatSections F family' (along g q.hg V) :=
  (flatEquiv F family' _).symm
    (liftSections q.hf (analyticCoordinates E) (analyticCoordinates F) (AddMonoidHom.id ℂ)
      q.hh q.he q.hg q.comm (analytic_pull E F g hg) V (flatEquiv E family V u))

/-- Pullback of a differential: compose local primitives with the map
on total spaces and differentiate in the new vertical coordinate. -/
def omegaPull (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (V : Opens S) (w : Omega D E f (preOpen q.hf V)) :
    Omega Z F h (preOpen q.hh (along g q.hg V)) :=
  dRel hh _ (q.analyticForms E F D Z hg he V ((poincare hf surj dim _).symm w))

theorem periods_pull (V : Opens S) (w : Omega D E f (preOpen q.hf V)) :
    flatPull E family F family' q hg V (periods D E family hf surj dim V w) =
      periods Z F family' hh surj' dim' (along g q.hg V)
        (omegaPull D E hf Z F q hg he hh surj dim V w) := by
  rw [flatPull,periods,Equiv.apply_symm_apply,periods,q.analyticEdge_pull E F D Z hg he]
  apply congrArg (flatEquiv F family' _).symm
  apply congrArg (LocalPrimitives.edge q.hh _)
  exact ((poincare hh surj' dim' _).symm_apply_apply _).symm

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [FiniteDimensional ℂ Z] [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  [IsManifold 𝓘(ℂ,F) 1 T] [IsManifold 𝓘(ℂ,Z) 1 Y] in
theorem hodgeMap_pull (V : Opens S) (u : flatSections E family V) :
    q.pullSections (PullSquare.ox D Z he) V (hodgeMap D E family hf V u) =
      hodgeMap Z F family' hh (along g q.hg V) (flatPull E family F family' q hg V u) := by
  rw [hodgeMap,hodgeMap,flatPull,Equiv.apply_symm_apply]
  exact q.analyticToOx_pull E F D Z hg he hf hh V _

end AnalyticSquares

section LinearPeriods

variable (V : Opens S) (a b : S → ℂ)
  (ha : ∀ s ∈ V, analyticGerms E s ↑a) (hb : ∀ s ∈ V, analyticGerms E s ↑b)

/-- The full section-ring combination of two atlases, on their common domain. -/
def combinePrimitives (ha : ∀ s ∈ V, analyticGerms E s ↑a)
    (hb : ∀ s ∈ V, analyticGerms E s ↑b)
    (p r : Primitives D E f (preOpen hf.continuous V)) :
    Primitives D E f (preOpen hf.continuous V) where
  code := mixRepresentative hf.continuous (analyticCoordinates E) analytic_ring a b ha hb p.code r.code
  reg z hz := by
    have h₁ : a ∘ f ∈ oxCoeff D X z := analyticToOx E D hf z _ ⟨a,ha _ hz,Eventually.of_forall (fun _ => rfl)⟩
    have h₂ : b ∘ f ∈ oxCoeff D X z := analyticToOx E D hf z _ ⟨b,hb _ hz,Eventually.of_forall (fun _ => rfl)⟩
    apply (oxCoeff_iff D z _).mpr
    exact mix_allowed (analyticCoordinates D) analytic_ring z
      ((oxCoeff_iff D z _).mp h₁) ((oxCoeff_iff D z _).mp h₂)
      ((oxCoeff_iff D z _).mp (p.reg z hz)) ((oxCoeff_iff D z _).mp (r.reg z hz))

theorem combinePrimitives_dz (p r : Primitives D E f (preOpen hf.continuous V))
    (z : X) (hz : f z ∈ V) (c : RelativeCurve.Projection D E f z) :
    c.deriv ((combinePrimitives D E hf V a b ha hb p r).code.rep z) z =
      a (f z) * c.deriv (p.code.rep z) z + b (f z) * c.deriv (r.code.rep z) z := by
  let m : AnalyticStalk E (f z) := ⟨↑a, ha _ hz⟩
  let n : AnalyticStalk E (f z) := ⟨↑b, hb _ hz⟩
  let u : AnalyticStalk D z := ⟨↑(p.code.rep z),(oxCoeff_iff D z _).mp (p.reg z hz)⟩
  let v : AnalyticStalk D z := ⟨↑(r.code.rep z),(oxCoeff_iff D z _).mp (r.reg z hz)⟩
  let φ := pullStalk E D f hf z
  have h : c.dzMap (φ m * u + φ n * v) = φ m * c.dzMap u + φ n * c.dzMap v := by
    rw [map_add,c.dz_base_mul hf m u,c.dz_base_mul hf n v]
  have e := congrArg Subtype.val h
  rw [c.dzMap_rep (v := (combinePrimitives D E hf V a b ha hb p r).code.rep z) rfl] at e
  change (↑(c.deriv _) : Germ (𝓝 z) ℂ) =
    (φ m).val * (c.dzMap u).val + (φ n).val * (c.dzMap v).val at e
  rw [c.dzMap_rep (v := p.code.rep z) rfl,c.dzMap_rep (v := r.code.rep z) rfl] at e
  exact (Germ.coe_eq.mp (show (_ : Germ (𝓝 z) ℂ) =
    ↑(fun y => a (f y) * c.deriv (p.code.rep z) y + b (f y) * c.deriv (r.code.rep z) y) from e)).eq_of_nhds

theorem combinePrimitives_periods (p r : Primitives D E f (preOpen hf.continuous V)) (s : V) :
    (periods D E family hf surj dim V (dRel hf _ (LocalPrimitives.form
      (combinePrimitives D E hf V a b ha hb p r)))).val s =
      (⟨↑a,ha s.val s.property⟩ : AnalyticStalk E s.val) •
        (periods D E family hf surj dim V (dRel hf _ (LocalPrimitives.form p))).val s +
      (⟨↑b,hb s.val s.property⟩ : AnalyticStalk E s.val) •
        (periods D E family hf surj dim V (dRel hf _ (LocalPrimitives.form r))).val s := by
  apply (scalarMap E (productsOfCurve family) s.val).injective
  let _ : Module (↥(analyticRing E s.val)) (holomorphic E (productsOfCurve family) s.val) :=
    rOneModule (productsOfCurve family) (analytic_local E) (analyticCoordinates E) s.val
  rw [map_add,map_smul,map_smul]
  have e (v : Primitives D E f (preOpen hf.continuous V)) :
      scalarMap E (productsOfCurve family) s.val
        ((periods D E family hf surj dim V (dRel hf _ (LocalPrimitives.form v))).val s) =
      openGerm hf.continuous (basic E f) V (clQ v.code) s.property :=
    congrArg (fun t => t.val s) (periods_of_primitives D E family hf surj dim V v)
  rw [e,e,e]
  apply (mixed_actual (productsOfCurve family) (analytic_local E) (analyticCoordinates E)
    analytic_ring s.val _ _ _ _ _).mp
  exact ⟨V,s.property,a,b,ha,hb,p.code,r.code,(combinePrimitives D E hf V a b ha hb p r).code,
    rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩


include ha hb in
/-- Linearity over holomorphic functions on the base. Each combination
is prescribed on actual coefficients in every projection chart. -/
theorem periods_linear (u v w : Omega D E f (preOpen hf.continuous V))
    (hw : ∀ z (c : RelativeCurve.Projection D E f z), f z ∈ V →
      w.coeff z c z = a (f z) * u.coeff z c z + b (f z) * v.coeff z c z)
    (s : V) :
    (periods D E family hf surj dim V w).val s =
      (⟨↑a,ha s.val s.property⟩ : AnalyticStalk E s.val) •
        (periods D E family hf surj dim V u).val s +
      (⟨↑b,hb s.val s.property⟩ : AnalyticStalk E s.val) •
        (periods D E family hf surj dim V v).val s := by
  obtain ⟨p',rfl⟩ := dRel_surjective hf surj dim _ u
  obtain ⟨r',rfl⟩ := dRel_surjective hf surj dim _ v
  revert hw
  refine Quotient.inductionOn₂ p' r' ?_
  intro p r hw
  have e : w = dRel hf _ (LocalPrimitives.form (combinePrimitives D E hf V a b ha hb p r)) := by
    apply Omega.ext
    intro x c z hz hc
    obtain ⟨d⟩ := RelativeCurve.Projection.exists_chart hf (surj z) dim
    rw [w.change x c z d z hz hc d.mem,Omega.change _ x c z d z hz hc d.mem]
    apply congrArg (fun t => c.deriv (fun y => (d.c y).2) z * t)
    rw [hw z d hz]
    change a (f z) * differentiated p z d z + b (f z) * differentiated r z d z =
      differentiated (combinePrimitives D E hf V a b ha hb p r) z d z
    rw [differentiated_apply p d hz d.mem,differentiated_apply r d hz d.mem,
      differentiated_apply _ d hz d.mem]
    exact (combinePrimitives_dz D E hf V a b ha hb p r z hz d).symm
  rw [e]
  exact combinePrimitives_periods D E family hf surj dim V a b ha hb p r s

end LinearPeriods

/-- Genuine section modules over the analytic functions on V. -/
abbrev flatModule (V : Opens S) :=
  (eta_iso E (productsOfCurve family)).source.sectionModule (ring_O E) V

abbrev oxModule (V : Opens S) :=
  (module_ox E D hf).sectionModule (ring_O E) V

def hodgeLinear (V : Opens S) :
    flatModule E family V →ₗ[(ring_O E).sectionRing V] oxModule D E hf V :=
  (analyticToOxSections E D hf (productsOfCurve family) V).comp
    ((eta_iso E (productsOfCurve family)).onOpen V).toLinearMap

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
  [IsManifold 𝓘(ℂ,E) 1 S] in
theorem hodgeLinear_apply (V : Opens S) (u : flatModule E family V) :
    oxSections E D hf V (hodgeLinear D E family hf V u) = hodgeMap D E family hf V u := rfl

theorem periods_kernel_linear (V : Opens S) (u : flatModule E family V) :
    u ∈ LinearMap.ker (hodgeLinear D E family hf V) ↔
      ∃! w : Omega D E f (preOpen hf.continuous V), periods D E family hf surj dim V w = u := by
  let e : oxModule D E hf V ≃ continuousSections hf.continuous (oxCoeff D X) V := oxSections E D hf V
  have hz : e 0 = LocalPrimitives.nullSection hf.continuous (oxCoeff D X) V :=
    oxSections_zero E D hf V
  rw [LinearMap.mem_ker,← e.injective.eq_iff,hz]
  exact periods_kernel D E family hf surj dim V u

/-- On sections the quotient by the image of relative differentials
embeds canonically as the image of c. -/
def quotientToImage (V : Opens S) :=
  @LinearMap.quotKerEquivRange ((ring_O E (S := S)).sectionRing V) (flatModule E family V)
    (oxModule D E hf V) _ _ _ _ _ (hodgeLinear D E family hf V)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
  [IsManifold 𝓘(ℂ,E) 1 S] in
theorem quotientToImage_integral (V : Opens S) (u : integralSections family V) :
    oxSections E D hf V
      (quotientToImage D E family hf V
        (Submodule.Quotient.mk (unitIntegral E family V u : flatModule E family V))).val =
      (integerToOx D family.continuous).mapSections family.continuous V u := by
  let e : oxModule D E hf V ≃ continuousSections hf.continuous (oxCoeff D X) V := oxSections E D hf V
  have h := @LinearMap.quotKerEquivRange_apply_mk ((ring_O E (S := S)).sectionRing V)
    (flatModule E family V) (oxModule D E hf V) _ _ _ _ _ (hodgeLinear D E family hf V)
    (unitIntegral E family V u)
  exact (congrArg e h).trans (hodgeMap_integral D E family hf V u)

/-- Exactness at the first two sheaves in the curve Hodge sequence.
The statements hold on every open, without cohomology and base-change
or a prior vector-bundle description of the structure-sheaf term. -/
theorem relativeHodgeKernel (V : Opens S) :
    Function.Injective (periods D E family hf surj dim V) ∧
    (∀ u : flatSections E family V,
      hodgeMap D E family hf V u = LocalPrimitives.nullSection hf.continuous (oxCoeff D X) V ↔
      ∃! w : Omega D E f (preOpen hf.continuous V), periods D E family hf surj dim V w = u) ∧
    (∀ u : integralSections family V, (∀ s : V,
      (unitIntegral E family V u).val s =
        (1 : AnalyticStalk E s.val) ⊗ₜ[ℤ] (show lattice (productsOfCurve family) s.val from u.val s)) ∧
      hodgeMap D E family hf V (unitIntegral E family V u) =
        (integerToOx D family.continuous).mapSections family.continuous V u) ∧
    (∀ (U : Opens S) (i : U ≤ V) (w : Omega D E f (preOpen hf.continuous V)),
      periods D E family hf surj dim U (Omega.res (pre_le hf.continuous i) w) =
        restrict i (periods D E family hf surj dim V w)) ∧
    (∀ (U : Opens S) (i : U ≤ V) (u : flatSections E family V),
      hodgeMap D E family hf U (restrict i u) =
        continuousRes hf.continuous i (hodgeMap D E family hf V u)) :=
  ⟨periods_injective D E family hf surj dim V,periods_kernel D E family hf surj dim V,
    fun u => ⟨unitIntegral_apply E family V u,hodgeMap_integral D E family hf V u⟩,
    fun _ i => periods_res D E family hf surj dim i,
    fun _ i => hodgeMap_res D E family hf i⟩


end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
