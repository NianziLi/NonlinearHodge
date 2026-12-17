import ComplexFiberBundle.Geometry.WeilCriterion.LiftedRelatorTorsion
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCharacterWindingDetection
import ComplexFiberBundle.Algebra.LieGroups.CartanSpanningReduction

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie
open NonlinearHodge.PaperGeometry.Weil
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
namespace ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private productSimplyConnected from ComplexFiberBundle.Algebra.LieGroups.ReductiveUniversalCoverProduct

variable {r : ℕ} {G S U : Type} [Group G] [TopologicalSpace G]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U]

theorem quotientCover {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace E G] [ChartedSpace F S]
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q) :
    IsCoveringMap q := by
  have proper := CartanFactors.properQuotient q hq
  have hm := proper.isClosedMap.isQuotientMap proper.continuous hq.1
  exact (hm.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (Set.finite_coe_iff.mp hq.2.1).isDiscrete).isCoveringMap

omit [IsTopologicalGroup S] [T2Space S] in
theorem characterHol {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace E G] [ChartedSpace F S]
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    [Finite q.ker] (i : Fin r) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,ℂ)
      (fun g => (torusQuotientCharacter q hq.1 i g : ℂ)) := by
  intro x
  obtain ⟨a, rfl⟩ := hq.1 x
  obtain ⟨Q,_,_,hb⟩ := hq.2.2.2
  obtain ⟨p,_,ht,_,hr,_⟩ := hb a
  have he := (mdifferentiableAt_pi_space.mp ht i).pow (Nat.card q.ker)
  apply he.congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  change (torusQuotientCharacter q hq.1 i y : ℂ) = ((p y).1 i : ℂ) ^ Nat.card q.ker
  conv => lhs; rw [← hy, torusQuotientCharacter_apply]
  exact Units.val_pow_eq_pow_val _ _

omit [IsTopologicalGroup S] [T2Space S] in
theorem centralHol {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace E G] [ChartedSpace F S]
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q) :
    MDifferentiable 𝓘(ℂ,Vec r) 𝓘(ℂ,E) (fun z => q (centralExponential z)) := by
  obtain ⟨Q,hQ,dQ,_⟩ := hq.2.2.2
  intro z
  have ht : MDifferentiableAt 𝓘(ℂ,Vec r) 𝓘(ℂ,Vec r)
      (fun u : Vec r => torusVec (centralExponential (H := S) u).1) z := by
    apply mdifferentiableAt_pi_space.mpr
    intro i
    exact mdifferentiableAt_iff_differentiableAt.mpr
      (Complex.differentiableAt_exp.comp z (differentiableAt_apply i z))
  have hs : MDifferentiableAt 𝓘(ℂ,Vec r) 𝓘(ℂ,F) (fun _ : Vec r => (1 : S)) z :=
    mdifferentiableAt_const
  exact ((dQ (centralExponential (H := S) z)).comp z (ht.prodMk hs)).congr_of_eventuallyEq
    (.of_forall fun y => (hQ (centralExponential y)).symm)

abbrev LogSpace (r : ℕ) := Multiplicative (Vec r)

def expTorus (r : ℕ) : LogSpace r →* Torus r where
  toFun u := (centralExponential (H := Unit) (Multiplicative.toAdd u)).1
  map_one' := by ext; simp [centralExponential]
  map_mul' := by intros; ext; simp [centralExponential]

theorem expOpen (r : ℕ) : IsOpenQuotientMap (expTorus r) := by
  let f : (i : Fin r) → Multiplicative ℂ → ℂˣ := fun _ => complexExponentialCover
  have he : ∀ i, IsOpenQuotientMap (f i) := fun _ =>
    ⟨complexExponentialCover_surjective,complexExponentialCover_continuous,
      complexExponentialCover_covering.isOpenMap⟩
  exact IsOpenQuotientMap.piMap he

def productMap (q : Torus r × S →* G) (u : U →* S) : LogSpace r × U →* G :=
  q.comp ((expTorus r).prodMap u)

private lemma localEquality {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} (hf : IsCoveringMap f) {g : Z → X}
    {z : Z} (hg : ContinuousAt g z) :
    ∀ᶠ w in 𝓝 z, f (g w) = f (g z) → g w = g z := by
  obtain ⟨e,he,h⟩ := hf.isLocalHomeomorph (g z)
  filter_upwards [hg (e.open_source.mem_nhds he)] with w hw
  intro hw'
  apply e.injOn hw he
  rw [h] at hw'
  exact hw'

omit [IsTopologicalGroup S] [T2Space S] in
theorem productCover (q : Torus r × S →* G) (u : U →* S)
    (hq : IsCoveringMap q) (sq : Surjective q) (hu : IsCoveringMap u) (su : Surjective u) :
    IsCoveringMap (productMap q u) ∧ Surjective (productMap q u) := by
  let p := productMap q u
  let R := (expTorus r).prodMap u
  have ho : IsOpenQuotientMap R := (expOpen r).prodMap ⟨su,hu.continuous,hu.isOpenMap⟩
  have hp : IsOpenQuotientMap p :=
    (show IsOpenQuotientMap q from ⟨sq,hq.continuous,hq.isOpenMap⟩).comp ho
  refine ⟨?_, hp.surjective⟩
  apply IsQuotientCoveringMap.isCoveringMap (G := ↥p.ker)
  apply hp.isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  have hc := localEquality hq (ho.continuous.continuousAt (x := z))
  have hc' := localEquality hu (continuous_snd.continuousAt (x := z))
  have ha : ∀ᶠ w : LogSpace r × U in 𝓝 z, ∀ i : Fin r,
      expTorus r w.1 i = expTorus r z.1 i →
        Multiplicative.toAdd w.1 i = Multiplicative.toAdd z.1 i := by
    apply eventually_all.mpr
    intro i
    let f : LogSpace r × U → Multiplicative ℂ :=
      fun x => Multiplicative.ofAdd (Multiplicative.toAdd x.1 i)
    have hf : Continuous f := (continuous_apply i).comp continuous_fst
    exact localEquality complexExponentialCover_covering (hf.continuousAt (x := z))
  obtain ⟨V,hV,hop,hz'⟩ := mem_nhds_iff.mp ((hc.and hc').and ha)
  refine ⟨V,hop,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hz',hz⟩,?_⟩⟩
  intro w hw
  obtain ⟨⟨a,b⟩,c⟩ := hV hw.1
  have h : R w = R z := a ((show p w = 1 from hw.2).trans (show p z = 1 from hz).symm)
  exact Prod.ext (show Multiplicative.toAdd w.1 = Multiplicative.toAdd z.1 from
    funext fun i => c i (congrArg (fun y : Torus r × S => y.1 i) h)) (b (congrArg Prod.snd h))

omit [Group U] [IsTopologicalGroup U] in
theorem productSimply (r : ℕ) [SimplyConnectedSpace U] : SimplyConnectedSpace (LogSpace r × U) := by
  let : SimplyConnectedSpace (LogSpace r) := (inferInstance : SimplyConnectedSpace (Vec r))
  exact productSimplyConnected _ _

omit [TopologicalSpace G] [TopologicalSpace S] [TopologicalSpace U]
    [IsTopologicalGroup S] [T2Space S] [IsTopologicalGroup U] in
theorem finiteSlice (q : Torus r × S →* G) (u : U →* S)
    (hq : Finite q.ker) (hu : Finite u.ker) :
    Finite ((productMap q u).comp (MonoidHom.inr (LogSpace r) U)).ker := by
  let R := ((expTorus r).prodMap u).comp (MonoidHom.inr (LogSpace r) U)
  let N := (q.comp R).ker
  let f : N →* q.ker :=
    { toFun := fun x => ⟨R x.val, x.property⟩
      map_one' := Subtype.ext (map_one R)
      map_mul' := fun x y => Subtype.ext (map_mul R x.val y.val) }
  let e : f.ker → u.ker := fun x => ⟨x.val.val,
    congrArg (fun t : q.ker => t.val.2) (show f x.val = 1 from x.property)⟩
  have hf : Injective e := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : u.ker => t.val) h))
  change Finite N
  exact f.finite_iff_finite_ker_range.mpr ⟨Finite.of_injective e hf, inferInstance⟩

end ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
end
