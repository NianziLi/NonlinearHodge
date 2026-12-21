import NonlinearBKNMorphism.Algebra.LieTheory.CartanProductDifferentialRank
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import NonlinearBKNMorphism.Algebra.LieTheory.CartanCosetSeparation
import NonlinearBKNMorphism.Algebra.LieTheory.ProperCentralImaginaryExponential
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Abel

/-!
Li–Sheng, proof of Proposition 5.28, line 2219.
Equality modulo K implies equality of the imaginary coordinates by
separation modulo L. Applying separation to the zero coordinate also
proves the trivial-intersection part of the real tangent splitting.
-/

open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanCosetSeparation

namespace ComplexFiberBundle.Algebra.LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]

private lemma cartanTranslateEq (L : Subgroup G) {x y : G}
    (h : x⁻¹ * y ∈ L) :
    (fun k : G => x * k) '' (L : Set G) =
      (fun k : G => y * k) '' (L : Set G) := by
  have incl (u v : G) (huv : u⁻¹ * v ∈ L) :
      (fun k : G => v * k) '' (L : Set G) ⊆
        (fun k : G => u * k) '' (L : Set G) := by
    rintro _ ⟨k,hk,rfl⟩
    refine ⟨u⁻¹ * v * k,L.mul_mem huv hk,?_⟩
    change u * (u⁻¹ * v * k) = v * k
    rw [← mul_assoc, mul_inv_cancel_left]
  have hyx : y⁻¹ * x ∈ L := by
    simpa only [mul_inv_rev, inv_inv] using L.inv_mem h
  exact Set.Subset.antisymm (incl y x hyx) (incl x y h)

/-- The first Cartan coordinate is determined by the right K-orbit,
including for nonnormal subgroups K of L. -/
lemma cartanCoordinateUniqueOnCosets
    (hG : IsComplexReductive E G) (L : Subgroup G)
    (hL : IsMaximalCompact L) (K : Subgroup L)
    {X Y : E} (hX : X ∈ subgroupLie E G L)
    (hY : Y ∈ subgroupLie E G L) {x y : G}
    (hx : ExpGraph E G (Complex.I • X) x)
    (hy : ExpGraph E G (Complex.I • Y) y)
    (a b : L)
    (he : (QuotientGroup.mk (x * (a : G)) : G ⧸ K.map L.subtype) =
      QuotientGroup.mk (y * (b : G))) : X = Y := by
  obtain ⟨k,_,hk⟩ := QuotientGroup.eq.mp he
  change (k : G) = (x * (a : G))⁻¹ * (y * (b : G)) at hk
  have hxy : x⁻¹ * y ∈ L := by
    have h : (a : G) * (k : G) * (b : G)⁻¹ ∈ L :=
      L.mul_mem (L.mul_mem a.property k.property) (L.inv_mem b.property)
    have e : (a : G) * (k : G) * (b : G)⁻¹ = x⁻¹ * y := by
      rw [hk]
      group
    rwa [e] at h
  exact cartanCosetSeparation hG L hL X Y hX hY hx hy
    (cartanTranslateEq L hxy)

private lemma cartanZeroGenerates :
    Generates E G 0 (0 : ℂ →+ Additive G) := by
  constructor
  · change MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (fun _ : ℂ => (1 : G))
    apply mdifferentiable_const
  · change chartD ℂ E (fun _ : ℂ => (1 : G)) 0 1 = 0
    rw [chartD, mfderiv_const] <;> rfl

/-- The compact real tangent space meets its imaginary multiple
trivially. The constant holomorphic one-parameter subgroup supplies
both the zero tangent vector and its exponential. -/
theorem cartanTangentDisjoint
    (hG : IsComplexReductive E G) (L : Subgroup G)
    (hL : IsMaximalCompact L) (X : E)
    (hX : X ∈ subgroupLie E G L)
    (hiX : Complex.I • X ∈ subgroupLie E G L) : X = 0 := by
  have hz : Generates E G 0 (0 : ℂ →+ Additive G) := cartanZeroGenerates
  have hzero : (0 : E) ∈ subgroupLie E G L :=
    ⟨0,hz,fun _ => L.one_mem⟩
  have hezero : ExpGraph E G (Complex.I • (0 : E)) (1 : G) := by
    rw [smul_zero]
    exact ⟨0,hz,rfl⟩
  obtain ⟨d,hd,hdL⟩ := hiX
  have hx : ExpGraph E G (Complex.I • X) (evalLine d 1) := ⟨d,hd,rfl⟩
  have hmem : evalLine d 1 ∈ L := by
    simpa only [Complex.ofReal_one] using hdL 1
  have hrel : (evalLine d 1)⁻¹ * (1 : G) ∈ L := by
    rw [mul_one]
    exact L.inv_mem hmem
  exact cartanCosetSeparation hG L hL X 0 hX hzero hx hezero
    (cartanTranslateEq L hrel)

open ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

lemma cartanLineScale {Z : E} {c : ℂ →+ Additive G}
    (hc : Generates E G Z c) (w : ℂ) :
    ∃ d : ℂ →+ Additive G, Generates E G (w • Z) d ∧
      ∀ z : ℂ, evalLine d z = evalLine c (z * w) := by
  let d : ℂ →+ Additive G :=
    { toFun := fun z => c (z * w)
      map_zero' := by rw [zero_mul, map_zero]
      map_add' := by
        intro z v
        rw [add_mul, map_add] }
  let s : ℂ → ℂ := fun z => z * w
  have hd (z : ℂ) : HasDerivAt s w z := by
    simpa only [one_mul] using (hasDerivAt_id' z).mul_const w
  have hs : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) s := fun z =>
    mdifferentiableAt_iff_differentiableAt.mpr (hd z).differentiableAt
  have hs₀ : s 0 = 0 := zero_mul _
  have hs₁ : chartD ℂ ℂ s 0 1 = w := by
    unfold chartD
    rw [mfderiv_eq_fderiv]
    exact (hd 0).deriv
  have he : chartD ℂ E (evalLine c ∘ s) 0 1 =
      chartD ℂ E (evalLine c) (s 0) (chartD ℂ ℂ s 0 1) := by
    unfold chartD
    rw [mfderiv_comp (0 : ℂ) (hc.1 (s 0)) (hs 0)]
    rfl
  refine ⟨d,⟨hc.1.comp hs,?_⟩,fun _ => rfl⟩
  change chartD ℂ E (evalLine c ∘ s) 0 1 = w • Z
  rw [he, hs₀, hs₁]
  simpa only [smul_eq_mul, mul_one, hc.2] using
    (chartD ℂ E (evalLine c) 0).map_smul w (1 : ℂ)

/-- Real rescaling preserves the compact subgroup's exponential condition. -/
lemma cartanTangentScale (L : Subgroup G)
    (X : ↥(subgroupLie E G L)) (t : ℝ) :
    (t : ℂ) • (X : E) ∈ subgroupLie E G L := by
  obtain ⟨c,hc,hL⟩ := X.property
  obtain ⟨d,hd,he⟩ := cartanLineScale hc (t : ℂ)
  refine ⟨d,hd,?_⟩
  intro s
  rw [he, ← Complex.ofReal_mul]
  exact hL (s * t)

/-- Rescaling a generating complex line by i constructs the imaginary
exponential of every compact tangent vector. -/
lemma cartanImaginaryExpExists (L : Subgroup G)
    (X : ↥(subgroupLie E G L)) :
    ∃ x : G, ExpGraph E G (Complex.I • (X : E)) x := by
  obtain ⟨c,hc,_⟩ := X.property
  obtain ⟨d,hd,_⟩ := cartanLineScale hc Complex.I
  exact ⟨evalLine d 1,d,hd,rfl⟩

noncomputable def cartanImaginaryExp (L : Subgroup G)
    (X : ↥(subgroupLie E G L)) : G :=
  Classical.choose (cartanImaginaryExpExists L X)

lemma cartanImaginaryExpGraph (L : Subgroup G)
    (X : ↥(subgroupLie E G L)) :
    ExpGraph E G (Complex.I • (X : E)) (cartanImaginaryExp L X) :=
  Classical.choose_spec (cartanImaginaryExpExists L X)

lemma cartanImaginaryExpEq (hG : IsComplexReductive E G)
    (L : Subgroup G) (X : ↥(subgroupLie E G L)) {x : G}
    (hx : ExpGraph E G (Complex.I • (X : E)) x) :
    cartanImaginaryExp L X = x := by
  obtain ⟨c,hc,ec⟩ := cartanImaginaryExpGraph L X
  obtain ⟨d,hd,ed⟩ := hx
  exact ec.symm.trans ((generatingLinesUnique hG.1 hG.2.1 hc hd 1).trans ed)

private lemma cartanCompactCosetEq (L : Subgroup G) (K : Subgroup L)
    (x : G) (a b : L) :
    (QuotientGroup.mk (x * (a : G)) : G ⧸ K.map L.subtype) =
      QuotientGroup.mk (x * (b : G)) ↔
    (QuotientGroup.mk a : L ⧸ K) = QuotientGroup.mk b := by
  rw [QuotientGroup.eq, QuotientGroup.eq, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]
  constructor
  · rintro ⟨k,hk,he⟩
    have h : k = a⁻¹ * b := Subtype.ext he
    exact h ▸ hk
  · intro h
    exact ⟨a⁻¹ * b,h,rfl⟩

/-- The map in the Cartan argument of Proposition 5.28, defined on
actual quotient spaces for arbitrary subgroups K of L. -/
noncomputable def cartanCosetMap (L : Subgroup G) (K : Subgroup L)
    (p : ↥(subgroupLie E G L) × (L ⧸ K)) : G ⧸ K.map L.subtype :=
  QuotientGroup.mk (cartanImaginaryExp L p.1 * ((Quotient.out p.2 : L) : G))

lemma cartanCosetMap_mk (L : Subgroup G) (K : Subgroup L)
    (X : ↥(subgroupLie E G L)) (a : L) :
    cartanCosetMap L K (X, QuotientGroup.mk a) =
      QuotientGroup.mk (cartanImaginaryExp L X * (a : G)) := by
  exact (cartanCompactCosetEq L K (cartanImaginaryExp L X)
    (Quotient.out (QuotientGroup.mk a : L ⧸ K)) a).mpr
      (Quotient.out_eq (QuotientGroup.mk a : L ⧸ K))

/-- Separation gives injectivity on G/K. Surjectivity on any one of
these quotients is equivalent to the global product factorization. -/
theorem cartanCosetMapProperties (hG : IsComplexReductive E G)
    (L : Subgroup G) (hL : IsMaximalCompact L) (K : Subgroup L) :
    (∀ (X : ↥(subgroupLie E G L)) (a : L) (x : G),
      ExpGraph E G (Complex.I • (X : E)) x →
      cartanCosetMap L K (X, QuotientGroup.mk a) =
        QuotientGroup.mk (x * (a : G))) ∧
    Function.Injective (cartanCosetMap (E := E) L K) ∧
    (Function.Surjective (cartanCosetMap (E := E) L K) ↔
      ∀ g : G, ∃ (X : ↥(subgroupLie E G L)) (x : G) (a : L),
        ExpGraph E G (Complex.I • (X : E)) x ∧ x * (a : G) = g) := by
  refine ⟨?_,?_,?_⟩
  · intro X a x hx
    rw [cartanCosetMap_mk, cartanImaginaryExpEq hG L X hx]
  · rintro ⟨X,u⟩ ⟨Y,v⟩ he
    obtain ⟨a,rfl⟩ : ∃ a : L, QuotientGroup.mk a = u := Quotient.exists_rep u
    obtain ⟨b,rfl⟩ : ∃ b : L, QuotientGroup.mk b = v := Quotient.exists_rep v
    rw [cartanCosetMap_mk, cartanCosetMap_mk] at he
    have hXY : X = Y := Subtype.ext
      (cartanCoordinateUniqueOnCosets hG L hL K X.property Y.property
        (cartanImaginaryExpGraph L X) (cartanImaginaryExpGraph L Y) a b he)
    subst Y
    exact Prod.ext rfl ((cartanCompactCosetEq L K (cartanImaginaryExp L X) a b).mp he)
  · constructor
    · intro h g
      obtain ⟨⟨X,u⟩,he⟩ := h (QuotientGroup.mk g)
      obtain ⟨a,rfl⟩ : ∃ a : L, QuotientGroup.mk a = u := Quotient.exists_rep u
      rw [cartanCosetMap_mk] at he
      obtain ⟨k,_,hk⟩ := QuotientGroup.eq.mp he
      change (k : G) = (cartanImaginaryExp L X * (a : G))⁻¹ * g at hk
      refine ⟨X,cartanImaginaryExp L X,a * k,cartanImaginaryExpGraph L X,?_⟩
      change cartanImaginaryExp L X * ((a : G) * (k : G)) = g
      rw [← mul_assoc, hk, mul_inv_cancel_left]
    · intro h q
      obtain ⟨g,rfl⟩ : ∃ g : G, QuotientGroup.mk g = q := Quotient.exists_rep q
      obtain ⟨X,x,a,hx,he⟩ := h g
      refine ⟨(X,QuotientGroup.mk a),?_⟩
      rw [cartanCosetMap_mk, cartanImaginaryExpEq hG L X hx, he]

private lemma cartanLineZero (c : ℂ →+ Additive G) :
    evalLine c 0 = 1 := by
  change c 0 = 0
  exact map_zero c

/-- The differential of multiplication at the identity adds velocities.
Both coordinate restrictions of multiplication are the identity. -/
private lemma cartanLineMulVelocity (hG : IsComplexReductive E G)
    {U V : E} {c d : ℂ →+ Additive G}
    (hc : Generates E G U c) (hd : Generates E G V d) :
    chartD ℂ E (fun z => evalLine c z * evalLine d z) 0 1 = U + V := by
  let m : G × G → G := fun p => p.1 * p.2
  have dm : MDifferentiable ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m := hG.1
  let D : (E × E) →L[ℂ] E :=
    mfderiv ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m (1,1)
  have vel {X Y : E} {a b : ℂ →+ Additive G}
      (ha : Generates E G X a) (hb : Generates E G Y b) :
      chartD ℂ E (fun z => evalLine a z * evalLine b z) 0 1 = D (X,Y) := by
    change chartD ℂ E (m ∘ (fun z => (evalLine a z,evalLine b z))) 0 1 = _
    unfold chartD
    rw [mfderiv_comp (0 : ℂ) (dm (evalLine a 0,evalLine b 0))
      ((ha.1 0).prodMk (hb.1 0)), mfderiv_prodMk (ha.1 0) (hb.1 0)]
    change mfderiv ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m
      (evalLine a 0,evalLine b 0)
      (chartD ℂ E (evalLine a) 0 1,chartD ℂ E (evalLine b) 0 1) = _
    rw [cartanLineZero,cartanLineZero,ha.2,hb.2] <;> rfl
  have hz : Generates E G 0 (0 : ℂ →+ Additive G) := cartanZeroGenerates
  have h₁ := vel hc hz
  have h₂ := vel hz hd
  have e₁ : (fun z => evalLine c z * evalLine (0 : ℂ →+ Additive G) z) =
      evalLine c := by
    funext z
    exact mul_one (evalLine c z)
  have e₂ : (fun z => evalLine (0 : ℂ →+ Additive G) z * evalLine d z) =
      evalLine d := by
    funext z
    exact one_mul (evalLine d z)
  rw [e₁,hc.2] at h₁
  rw [e₂,hd.2] at h₂
  have hp : (U,V) = (U,(0 : E)) + ((0 : E),V) :=
    Prod.ext (add_zero U).symm (zero_add V).symm
  rw [vel hc hd,hp,map_add,← h₁,← h₂]

/-- Cartan multiplication before taking the right quotient. -/
noncomputable def cartanProductMap (L : Subgroup G)
    (p : ↥(subgroupLie E G L) × L) : G :=
  cartanImaginaryExp L p.1 * (p.2 : G)

/-- Li–Sheng, Proposition 5.28, Cartan coordinates at the identity.
The real path through (0,1) in the directions (X,A) has a holomorphic
extension with velocity iX+A. Separation modulo L shows that this
velocity vanishes precisely when both directions vanish. -/
theorem cartanProductRadialDifferential (hG : IsComplexReductive E G)
    (L : Subgroup G) (hL : IsMaximalCompact L)
    (X A : ↥(subgroupLie E G L)) :
    ∃ (a : ℝ → L) (c : ℂ →+ Additive G) (f : ℂ → G),
      Generates E G (A : E) c ∧
      (∀ t : ℝ, (a t : G) = evalLine c (t : ℂ)) ∧
      (∀ t : ℝ, f (t : ℂ) = cartanProductMap (E := E) L
        (⟨(t : ℂ) • (X : E),cartanTangentScale L X t⟩,a t)) ∧
      f 0 = 1 ∧ MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) f ∧
      chartD ℂ E f 0 1 = Complex.I • (X : E) + (A : E) ∧
      (chartD ℂ E f 0 1 = 0 ↔ (X : E) = 0 ∧ (A : E) = 0) := by
  obtain ⟨c,hc,hcL⟩ := A.property
  obtain ⟨d,hd,_⟩ := cartanImaginaryExpGraph L X
  let a : ℝ → L := fun t => ⟨evalLine c (t : ℂ),hcL t⟩
  let f : ℂ → G := fun z => evalLine d z * evalLine c z
  have hv : chartD ℂ E f 0 1 = Complex.I • (X : E) + (A : E) :=
    cartanLineMulVelocity hG hd hc
  refine ⟨a,c,f,hc,fun _ => rfl,?_,?_,?_,hv,?_⟩
  · intro t
    let Y : ↥(subgroupLie E G L) :=
      ⟨(t : ℂ) • (X : E),cartanTangentScale L X t⟩
    have ht : ExpGraph E G (Complex.I • (Y : E)) (evalLine d (t : ℂ)) := by
      change ExpGraph E G (Complex.I • ((t : ℂ) • (X : E))) _
      rw [smul_comm Complex.I (t : ℂ) (X : E)]
      obtain ⟨b,hb,he⟩ := cartanLineScale hd (t : ℂ)
      exact ⟨b,hb,by rw [he,one_mul]⟩
    change evalLine d (t : ℂ) * evalLine c (t : ℂ) =
      cartanImaginaryExp L Y * evalLine c (t : ℂ)
    rw [cartanImaginaryExpEq hG L Y ht]
  · change evalLine d 0 * evalLine c 0 = 1
    rw [cartanLineZero,cartanLineZero,one_mul]
  · have hp : MDifferentiable 𝓘(ℂ,ℂ) ((𝓘(ℂ,E)).prod (𝓘(ℂ,E)))
        (fun z => (evalLine d z,evalLine c z)) :=
      fun z => (hd.1 z).prodMk (hc.1 z)
    have hm : MDifferentiable ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E)
        (fun p : G × G => p.1 * p.2) := hG.1
    exact hm.comp hp
  · rw [hv]
    constructor
    · intro he
      have hneg : -(A : E) ∈ subgroupLie E G L := by
        simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul] using
          cartanTangentScale L A (-1)
      have hi : Complex.I • (X : E) ∈ subgroupLie E G L := by
        rw [eq_neg_of_add_eq_zero_left he]
        exact hneg
      have hx := cartanTangentDisjoint hG L hL (X : E) X.property hi
      rw [hx,smul_zero,zero_add] at he
      exact ⟨hx,he⟩
    · rintro ⟨hx,ha⟩
      rw [hx,ha,smul_zero,add_zero]

end ComplexFiberBundle.Algebra.LieGroups


open Filter IsManifold
open scoped Topology

namespace ComplexFiberBundle.Algebra.LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]

/-- In coordinates centered at the identity, the restrictions of the
local product to both coordinate axes determine its full derivative. -/
private lemma cartanLocalProductDerivative (m : E × E → E)
    (hm : DifferentiableAt ℂ m 0)
    (hl : ∀ᶠ x in 𝓝 (0 : E), m (x,0) = x)
    (hr : ∀ᶠ x in 𝓝 (0 : E), m (0,x) = x) :
    HasFDerivAt m (ContinuousLinearMap.fst ℂ E E +
      ContinuousLinearMap.snd ℂ E E) 0 := by
  let D := fderiv ℂ m 0
  have hd : HasFDerivAt m D 0 := hm.hasFDerivAt
  have axis (j : E →L[ℂ] E × E)
      (hj : (m ∘ j) =ᶠ[𝓝 (0 : E)] (id : E → E)) (x : E) :
      D (j x) = x := by
    have hdj : HasFDerivAt m D (j 0) := by
      rw [map_zero]
      exact hd
    have h₁ : HasFDerivAt (m ∘ j) (D.comp j) (0 : E) :=
      hdj.comp (0 : E) j.hasFDerivAt
    have h₂ : HasFDerivAt (m ∘ j) (ContinuousLinearMap.id ℂ E) (0 : E) := by
      have hi : HasFDerivAt (id : E → E) (ContinuousLinearMap.id ℂ E) (0 : E) :=
        (ContinuousLinearMap.id ℂ E).hasFDerivAt
      exact hi.congr_of_eventuallyEq hj
    exact DFunLike.congr_fun (h₁.unique h₂) x
  let l : E →L[ℂ] E × E :=
    (ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] E)
  let r : E →L[ℂ] E × E :=
    (0 : E →L[ℂ] E).prod (ContinuousLinearMap.id ℂ E)
  have dl (x : E) : D (x,0) = x := axis l hl x
  have dr (x : E) : D (0,x) = x := axis r hr x
  have he : D = ContinuousLinearMap.fst ℂ E E +
      ContinuousLinearMap.snd ℂ E E := by
    apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    change D (x,y) = x + y
    have hp : (x,y) = (x,(0 : E)) + ((0 : E),y) :=
      Prod.ext (add_zero x).symm (zero_add y).symm
    rw [hp,map_add,dl,dr]
  rw [← he]
  exact hd

/-- Li–Sheng, Proposition 5.28, local coordinates for constructing the
exponential in the Cartan product. The original complex manifold atlas
supplies a centered coordinate map. Multiplication is holomorphic near
the origin and its derivative is addition on the entire model space. -/
theorem cartanLocalProductCoordinates (hG : IsComplexReductive E G) :
    ∃ e : OpenPartialHomeomorph G E,
      (1 : G) ∈ e.source ∧ e 1 = 0 ∧
      (∀ᶠ g in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e g) ∧
      (∀ᶠ x in 𝓝 (0 : E), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm x) ∧
      (let m : E × E → E := fun p => e (e.symm p.1 * e.symm p.2)
       (∀ᶠ p in 𝓝 (0 : E × E), DifferentiableAt ℂ m p) ∧
       HasFDerivAt m (ContinuousLinearMap.fst ℂ E E +
         ContinuousLinearMap.snd ℂ E E) 0) := by
  let a := chartAt E (1 : G)
  have ha : (1 : G) ∈ a.source := mem_chart_source E (1 : G)
  let t : E ≃ₜ E := Homeomorph.addRight (-(a 1))
  let e : OpenPartialHomeomorph G E := a.trans t.toOpenPartialHomeomorph
  have he : (1 : G) ∈ e.source := ⟨ha,Set.mem_univ _⟩
  have he₀ : e 1 = 0 := add_neg_cancel (a 1)
  have ht₀ : (0 : E) ∈ e.target := by
    rw [← he₀]
    exact e.map_source he
  have hi₀ : e.symm 0 = 1 := by
    rw [← he₀,e.left_inv he]
  have dt : Differentiable ℂ (t : E → E) := by
    change Differentiable ℂ (fun x : E => x + -(a 1))
    exact differentiable_id.add (differentiable_const _)
  have ti : (t.symm : E → E) = fun x => x + a 1 := by
    funext x
    apply t.injective
    rw [t.apply_symm_apply]
    change x = x + a 1 + -(a 1)
    rw [add_assoc,add_neg_cancel,add_zero]
  have dti : Differentiable ℂ (t.symm : E → E) := by
    rw [ti]
    exact differentiable_id.add (differentiable_const _)
  have de : ∀ᶠ g in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e g := by
    filter_upwards [a.open_source.mem_nhds ha] with g hg
    have hca : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ a g :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (1 : G)) hg
    have da : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a g :=
      hca.mdifferentiableAt (by simp)
    have dtg : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) t (a g) :=
      mdifferentiableAt_iff_differentiableAt.mpr (dt (a g))
    exact dtg.comp g da
  have di : ∀ᶠ x in 𝓝 (0 : E), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm x := by
    filter_upwards [e.open_target.mem_nhds ht₀] with x hx
    have hax : t.symm x ∈ a.target := hx.2
    have hca : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ a.symm (t.symm x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (1 : G)) hax
    have da : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a.symm (t.symm x) :=
      hca.mdifferentiableAt (by simp)
    have dtx : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) t.symm x :=
      mdifferentiableAt_iff_differentiableAt.mpr (dti x)
    exact da.comp x dtx
  let P : E × E → G × G := fun p => (e.symm p.1,e.symm p.2)
  let b : E × E → G := fun p => e.symm p.1 * e.symm p.2
  let m : E × E → E := fun p => e (b p)
  have hf : Tendsto (fun p : E × E => p.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have hs : Tendsto (fun p : E × E => p.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  have dP : ∀ᶠ p in 𝓝 (0 : E × E),
      MDifferentiableAt 𝓘(ℂ,E × E) ((𝓘(ℂ,E)).prod 𝓘(ℂ,E)) P p := by
    filter_upwards [hf.eventually di,hs.eventually di] with p h₁ h₂
    have df : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun q : E × E => q.1) p :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
    have ds : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun q : E × E => q.2) p :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
    exact (h₁.comp p df).prodMk (h₂.comp p ds)
  have db : ∀ᶠ p in 𝓝 (0 : E × E), MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) b p := by
    filter_upwards [dP] with p hp
    exact (hG.1 (P p)).comp p hp
  have hb₀ : b 0 = 1 := by
    change e.symm 0 * e.symm 0 = 1
    rw [hi₀,one_mul]
  have hb : Tendsto b (𝓝 0) (𝓝 1) := by
    rw [← hb₀]
    exact db.self_of_nhds.continuousAt
  have dm : ∀ᶠ p in 𝓝 (0 : E × E), DifferentiableAt ℂ m p := by
    filter_upwards [db,hb.eventually de] with p hp hq
    exact mdifferentiableAt_iff_differentiableAt.mp (hq.comp p hp)
  refine ⟨e,he,he₀,de,di,dm,?_⟩
  apply cartanLocalProductDerivative m dm.self_of_nhds
  · filter_upwards [e.open_target.mem_nhds ht₀] with x hx
    change e (e.symm x * e.symm 0) = x
    rw [hi₀,mul_one,e.right_inv hx]
  · filter_upwards [e.open_target.mem_nhds ht₀] with x hx
    change e (e.symm 0 * e.symm x) = x
    rw [hi₀,one_mul,e.right_inv hx]

end ComplexFiberBundle.Algebra.LieGroups


namespace ComplexFiberBundle.Algebra.LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]

/-- Subdivision of a complex one-parameter subgroup inside its defining ball. -/
private lemma cartanGermSubdivision (f : E → G) (r : ℝ)
    (hzero : f 0 = 1)
    (hadd : ∀ (X : E) (s t : ℂ), ‖s • X‖ < r → ‖t • X‖ < r →
      f ((s + t) • X) = f (s • X) * f (t • X))
    (X : E) (hx : ‖X‖ < r) (n : ℕ) (hn : n ≠ 0) :
    f X = f ((n : ℂ)⁻¹ • X) ^ n := by
  let Y := (n : ℂ)⁻¹ • X
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : (n : ℂ) • Y = X := smul_inv_smul₀ hn' X
  have hb (k : ℕ) (hk : k ≤ n) : ‖(k : ℂ) • Y‖ < r := by
    have hle : ‖(k : ℂ) • Y‖ ≤ ‖(n : ℂ) • Y‖ := by
      rw [norm_smul (k : ℂ) Y,norm_smul (n : ℂ) Y,
        Complex.norm_natCast,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (norm_nonneg Y)
    rw [he] at hle
    exact lt_of_le_of_lt hle hx
  have h₁ : ‖(1 : ℂ) • Y‖ < r := by
    simpa only [Nat.cast_one] using hb 1 (Nat.one_le_iff_ne_zero.mpr hn)
  have hp (k : ℕ) (hk : k ≤ n) : f ((k : ℂ) • Y) = f Y ^ k := by
    induction k with
    | zero => rw [Nat.cast_zero,zero_smul,hzero,pow_zero]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      rw [Nat.cast_succ,hadd Y (k : ℂ) 1 (hb k hk') h₁,
        one_smul,ih hk',pow_succ]
  have h := hp n le_rfl
  rw [he] at h
  exact h

private lemma cartanSmallSubdivision (X : E) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ‖(n : ℂ)⁻¹ • X‖ < r := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hn
  have hc : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hi
  have hs : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • X) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hc.smul (tendsto_const_nhds (x := X))
  have ht : Tendsto (fun n : ℕ => ‖(n : ℂ)⁻¹ • X‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hs.norm
  exact ht.eventually (Iio_mem_nhds hr)

/-- Li–Sheng, proof of Proposition 5.28. A local holomorphic exponential
with the addition law on complex lines extends by subdivision to the whole
Lie algebra. Its velocity is recorded in the original manifold coordinates.
Common refinements make the extension independent of the subdivision. -/
theorem cartanExtendExponentialGerm (hG : IsComplexReductive E G)
    (f : E → G) (r : ℝ) (hr : 0 < r) (hzero : f 0 = 1)
    (hf : ∀ X : E, ‖X‖ < r → MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f X)
    (hadd : ∀ (X : E) (s t : ℂ), ‖s • X‖ < r → ‖t • X‖ < r →
      f ((s + t) • X) = f (s • X) * f (t • X)) :
    ∃ F : E → G,
      (∀ X : E, ‖X‖ < r → F X = f X) ∧
      MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) F ∧ F 0 = 1 ∧
      (∀ (X : E) (s t : ℂ),
        F ((s + t) • X) = F (s • X) * F (t • X)) ∧
      ∀ X : E, ExpGraph E G (chartD E E f 0 X) (F X) := by
  classical
  have small (X : E) : ∀ᶠ n : ℕ in atTop, ‖(n : ℂ)⁻¹ • X‖ < r :=
    cartanSmallSubdivision X hr
  have existsN (X : E) : ∃ n : ℕ, n ≠ 0 ∧ ‖(n : ℂ)⁻¹ • X‖ < r := by
    obtain ⟨n,hn,hx⟩ := ((eventually_gt_atTop (0 : ℕ)).and (small X)).exists
    exact ⟨n,hn.ne',hx⟩
  let N : E → ℕ := fun X => Classical.choose (existsN X)
  let F : E → G := fun X => f ((N X : ℂ)⁻¹ • X) ^ N X
  have rep (X : E) (n : ℕ) (hn : n ≠ 0) (hx : ‖(n : ℂ)⁻¹ • X‖ < r) :
      F X = f ((n : ℂ)⁻¹ • X) ^ n := by
    let m := N X
    have hm : m ≠ 0 ∧ ‖(m : ℂ)⁻¹ • X‖ < r := Classical.choose_spec (existsN X)
    change f ((m : ℂ)⁻¹ • X) ^ m = _
    rw [cartanGermSubdivision f r hzero hadd _ hm.2 n hn,
      cartanGermSubdivision f r hzero hadd _ hx m hm.1,
      ← pow_mul,← pow_mul,smul_comm (n : ℂ)⁻¹ (m : ℂ)⁻¹ X,Nat.mul_comm n m]
  have localEq (X : E) (hx : ‖X‖ < r) : F X = f X := by
    have h : ‖((1 : ℕ) : ℂ)⁻¹ • X‖ < r := by
      simpa only [Nat.cast_one,inv_one,one_smul] using hx
    simpa only [Nat.cast_one,inv_one,one_smul,pow_one] using
      rep X 1 one_ne_zero h
  have hFzero : F 0 = 1 := (localEq 0 (by simpa only [norm_zero] using hr)).trans hzero
  have hFeq : F =ᶠ[𝓝 (0 : E)] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with X hx
    exact localEq X (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  have powers (n : ℕ) : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun g : G => g ^ n) := by
    induction n with
    | zero =>
      simp only [pow_zero]
      exact mdifferentiable_const
    | succ n ih =>
      simp only [pow_succ]
      have hp : MDifferentiable 𝓘(ℂ,E) ((𝓘(ℂ,E)).prod 𝓘(ℂ,E))
          (fun x : G => (x ^ n,x)) := by
        intro g
        have di : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (id : G → G) g :=
          mdifferentiableAt_id
        exact (ih g).prodMk di
      have hm : MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E)
          (fun p : G × G => p.1 * p.2) := hG.1
      exact hm.comp hp
  have dF : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) F := by
    intro X
    obtain ⟨n,hn,hx⟩ := existsN X
    let u : E →L[ℂ] E := (n : ℂ)⁻¹ • ContinuousLinearMap.id ℂ E
    have du : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) u X :=
      mdifferentiableAt_iff_differentiableAt.mpr u.differentiableAt
    have hu : ‖u X‖ < r := hx
    have dh : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E)
        (fun Y : E => f (u Y) ^ n) X :=
      (powers n (f (u X))).comp X ((hf (u X) hu).comp X du)
    apply dh.congr_of_eventuallyEq
    filter_upwards [u.continuous.continuousAt.norm.eventually (Iio_mem_nhds hu)] with Y hY
    exact rep Y n hn hY
  have addF (X : E) (s t : ℂ) :
      F ((s + t) • X) = F (s • X) * F (t • X) := by
    obtain ⟨n,hn,hs,ht,hu⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((small (s • X)).and ((small (t • X)).and (small ((s + t) • X))))).exists
    rw [rep _ n hn.ne' hu,rep _ n hn.ne' hs,rep _ n hn.ne' ht]
    let Y := (n : ℂ)⁻¹ • X
    have scale (a : ℂ) : (n : ℂ)⁻¹ • (a • X) = a • Y :=
      smul_comm (n : ℂ)⁻¹ a X
    rw [scale s] at hs
    rw [scale t] at ht
    have hc : Commute (f (s • Y)) (f (t • Y)) := by
      change f (s • Y) * f (t • Y) = f (t • Y) * f (s • Y)
      rw [← hadd Y s t hs ht,← hadd Y t s ht hs,add_comm s t]
    rw [scale (s + t),scale s,scale t,hadd Y s t hs ht,hc.mul_pow]
  refine ⟨F,localEq,dF,hFzero,addF,?_⟩
  intro X
  let c : ℂ →+ Additive G :=
    { toFun := fun z => Additive.ofMul (F (z • X))
      map_zero' := by
        change F ((0 : ℂ) • X) = 1
        rw [zero_smul,hFzero]
      map_add' := by
        intro z w
        exact addF X z w }
  let s : ℂ → E := fun z => z • X
  have ds (z : ℂ) : HasDerivAt s X z := by
    simpa only [one_smul] using (hasDerivAt_id' z).smul_const X
  have hs : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s := fun z =>
    mdifferentiableAt_iff_differentiableAt.mpr (ds z).differentiableAt
  have hs₀ : s 0 = 0 := zero_smul ℂ X
  have hs₁ : chartD ℂ E s 0 1 = X := by
    unfold chartD
    rw [mfderiv_eq_fderiv]
    exact (ds 0).deriv
  have hd : chartD E E F 0 = chartD E E f 0 := by
    unfold chartD
    apply Filter.EventuallyEq.mfderiv_eq
    exact hFeq
  have chain : chartD ℂ E (F ∘ s) 0 1 =
      chartD E E F (s 0) (chartD ℂ E s 0 1) := by
    unfold chartD
    rw [mfderiv_comp (0 : ℂ) (dF (s 0)) (hs 0)]
    rfl
  refine ⟨c,⟨dF.comp hs,?_⟩,?_⟩
  · change chartD ℂ E (F ∘ s) 0 1 = chartD E E f 0 X
    rw [chain,hs₀,hs₁,hd]
  · change F ((1 : ℂ) • X) = F X
    rw [one_smul]

end ComplexFiberBundle.Algebra.LieGroups

namespace ComplexFiberBundle.Algebra.LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]

private lemma cartanGeometricLimit (v : ℕ → E) (B : ℝ) (hB : 0 ≤ B)
    (hstep : ∀ n : ℕ, dist (v n) (v (n+1)) ≤ B * (3/4 : ℝ)^n) :
    ∃ y : E, Tendsto v atTop (𝓝 y) ∧
      ∀ n : ℕ, dist (v n) y ≤ 4 * B * (3/4 : ℝ)^n := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  have tail (n m : ℕ) (hm : n ≤ m) :
      dist (v n) (v m) + 4 * B * (3/4 : ℝ)^m ≤ 4 * B * (3/4 : ℝ)^n := by
    induction m, hm using Nat.le_induction with
    | base => rw [dist_self,zero_add]
    | succ m hm ih =>
      rw [pow_succ]
      linarith [dist_triangle (v n) (v m) (v (m+1)),hstep m]
  have bound (n m : ℕ) (hm : n ≤ m) :
      dist (v n) (v m) ≤ 4 * B * (3/4 : ℝ)^n := by
    have hp : 0 ≤ 4 * B * (3/4 : ℝ)^m := by positivity
    exact (le_add_of_nonneg_right hp).trans (tail n m hm)
  have decay : Tendsto (fun n : ℕ => 4 * B * (3/4 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 4 * B)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num))
  have hc : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (decay.eventually (Iio_mem_nhds hε))
    refine ⟨N,?_⟩
    intro m hm n hn
    rcases le_total m n with h | h
    · exact lt_of_le_of_lt (bound m n h) (hN m hm)
    · rw [dist_comm]
      exact lt_of_le_of_lt (bound n m h) (hN n hn)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,hy,?_⟩
  intro n
  have hd : Tendsto (fun m => dist (v n) (v m)) atTop (𝓝 (dist (v n) y)) :=
    (tendsto_const_nhds (x := v n)).dist hy
  apply le_of_tendsto hd
  filter_upwards [eventually_ge_atTop n] with m hm
  exact bound n m hm

/-- Li–Sheng, Proposition 5.28, construction of local exponential coordinates.
For the local square root in centered group coordinates, normalized iterates
converge uniformly to a logarithm with identity derivative. The scaling law
conjugates the square root to multiplication by one half. -/
theorem cartanRootLinearization (u : E → E) (r C : ℝ)
    (hr : 0 < r) (hC : 0 ≤ C)
    (hu : ∀ x : E, ‖x‖ < r → ‖u x‖ ≤ (3/5 : ℝ) * ‖x‖)
    (herr : ∀ x : E, ‖x‖ < r → ‖(2 : ℂ) • u x - x‖ ≤ C * ‖x‖^2) :
    ∃ l : E → E, l 0 = 0 ∧
      HasFDerivAt l (ContinuousLinearMap.id ℂ E) 0 ∧
      (∀ x : E, ‖x‖ < r → (2 : ℂ) • l (u x) = l x) ∧
      (∀ x : E, ‖x‖ < r → ‖l x - x‖ ≤ 4 * C * ‖x‖^2) ∧
      TendstoUniformlyOn (fun (n : ℕ) (x : E) => (2 : ℂ)^n • u^[n] x)
        l atTop (Metric.ball (0 : E) r) := by
  classical
  let v : E → ℕ → E := fun x n => (2 : ℂ)^n • u^[n] x
  have stable (x : E) (hx : ‖x‖ < r) : ‖u x‖ < r := by
    have hn := norm_nonneg x
    linarith [hu x hx]
  have iter (x : E) (hx : ‖x‖ < r) (n : ℕ) :
      ‖u^[n] x‖ < r ∧ ‖u^[n] x‖ ≤ (3/5 : ℝ)^n * ‖x‖ := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply,pow_zero,one_mul]
      exact ⟨hx,le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ]
      refine ⟨stable _ ih.1,?_⟩
      calc
        ‖u (u^[n] x)‖ ≤ (3/5 : ℝ) * ‖u^[n] x‖ := hu _ ih.1
        _ ≤ (3/5 : ℝ) * ((3/5 : ℝ)^n * ‖x‖) :=
          mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = (3/5 : ℝ)^n * (3/5) * ‖x‖ := by ring
  have step (x : E) (hx : ‖x‖ < r) (n : ℕ) :
      dist (v x n) (v x (n+1)) ≤ (C * ‖x‖^2) * (3/4 : ℝ)^n := by
    have hi := iter x hx n
    have h₂ : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    have hp : (2 : ℝ)^n * ((3/5 : ℝ)^n)^2 ≤ (3/4 : ℝ)^n := by
      rw [← pow_mul,Nat.mul_comm n 2,pow_mul,← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    rw [dist_comm,dist_eq_norm]
    change ‖(2 : ℂ)^(n+1) • u^[n+1] x - (2 : ℂ)^n • u^[n] x‖ ≤ _
    rw [Function.iterate_succ_apply',pow_succ,mul_smul,← smul_sub,
      norm_smul,norm_pow,h₂]
    calc
      (2 : ℝ)^n * ‖(2 : ℂ) • u (u^[n] x) - u^[n] x‖
          ≤ (2 : ℝ)^n * (C * ‖u^[n] x‖^2) :=
            mul_le_mul_of_nonneg_left (herr _ hi.1) (by positivity)
      _ ≤ (2 : ℝ)^n * (C * ((3/5 : ℝ)^n * ‖x‖)^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hi.2 2) hC
      _ = (C * ‖x‖^2) * ((2 : ℝ)^n * ((3/5 : ℝ)^n)^2) := by ring
      _ ≤ (C * ‖x‖^2) * (3/4 : ℝ)^n :=
        mul_le_mul_of_nonneg_left hp (by positivity)
  have existsLimit (x : E) : ∃ y : E, ‖x‖ < r →
      Tendsto (v x) atTop (𝓝 y) ∧
      ∀ n : ℕ, dist (v x n) y ≤ 4 * (C * ‖x‖^2) * (3/4 : ℝ)^n := by
    by_cases hx : ‖x‖ < r
    · obtain ⟨y,hy⟩ := cartanGeometricLimit (v x) (C * ‖x‖^2)
        (by positivity) (step x hx)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  let l : E → E := fun x => Classical.choose (existsLimit x)
  have hl (x : E) (hx : ‖x‖ < r) :
      Tendsto (v x) atTop (𝓝 (l x)) ∧
      ∀ n : ℕ, dist (v x n) (l x) ≤ 4 * (C * ‖x‖^2) * (3/4 : ℝ)^n :=
    Classical.choose_spec (existsLimit x) hx
  have approx (x : E) (hx : ‖x‖ < r) : ‖l x - x‖ ≤ 4 * C * ‖x‖^2 := by
    have h := (hl x hx).2 0
    rw [dist_comm,dist_eq_norm] at h
    simpa only [v,pow_zero,Function.iterate_zero_apply,one_smul,mul_one,
      mul_assoc] using h
  have lzero : l 0 = 0 := by
    have h := approx 0 (by simpa only [norm_zero] using hr)
    simpa using h
  have dl : HasFDerivAt l (ContinuousLinearMap.id ℂ E) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have ht : Tendsto (fun x : E => 4 * C * ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero,mul_zero] using
        (tendsto_const_nhds (x := 4 * C)).mul
          (continuous_norm.continuousAt (x := (0 : E))).tendsto
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr,
      ht.eventually (Iio_mem_nhds hε)] with x hx he
    have hx' : ‖x‖ < r := by
      simpa only [Metric.mem_ball,dist_zero_right] using hx
    have he' : 4 * C * ‖x‖ < ε := he
    simp only [zero_add,lzero,sub_zero,ContinuousLinearMap.id_apply]
    calc
      ‖l x - x‖ ≤ 4 * C * ‖x‖^2 := approx x hx'
      _ = 4 * C * ‖x‖ * ‖x‖ := by ring
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right he'.le (norm_nonneg x)
  refine ⟨l,lzero,dl,?_,approx,?_⟩
  · intro x hx
    have hs : Tendsto (fun n : ℕ => (2 : ℂ) • v (u x) n) atTop
        (𝓝 ((2 : ℂ) • l (u x))) :=
      (tendsto_const_nhds (x := (2 : ℂ))).smul (hl (u x) (stable x hx)).1
    have he : (fun n : ℕ => (2 : ℂ) • v (u x) n) =
        (fun n : ℕ => v x (n+1)) := by
      funext n
      change (2 : ℂ) • ((2 : ℂ)^n • u^[n] (u x)) =
        (2 : ℂ)^(n+1) • u^[n+1] x
      rw [Function.iterate_succ_apply,pow_succ',mul_smul]
    rw [he] at hs
    have hshift : Tendsto (fun n : ℕ => v x (n+1)) atTop (𝓝 (l x)) :=
      (hl x hx).1.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hs hshift
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hd : Tendsto (fun n : ℕ => 4 * (C * r^2) * (3/4 : ℝ)^n)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 4 * (C * r^2))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num))
    filter_upwards [hd.eventually (Iio_mem_nhds hε)] with n hn
    intro x hx
    have hx' : ‖x‖ < r := by
      simpa only [Metric.mem_ball,dist_zero_right] using hx
    have hb : 4 * (C * ‖x‖^2) * (3/4 : ℝ)^n ≤
        4 * (C * r^2) * (3/4 : ℝ)^n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg x) hx'.le 2) hC
    have hdist : dist (v x n) (l x) < ε :=
      lt_of_le_of_lt (((hl x hx').2 n).trans hb) hn
    first
    | exact hdist
    | exact (dist_comm (l x) (v x n)).trans_lt hdist

end ComplexFiberBundle.Algebra.LieGroups

namespace ComplexFiberBundle.Algebra.LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]

/-- A differentiable map agreeing with dyadic scaling along a ray agrees
with its derivative on that ray. -/
private lemma cartanDyadicLinear {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (f : V → E) (A : V →L[ℂ] E)
    (hzero : f 0 = 0) (hf : HasFDerivAt f A 0) (p : V)
    (step : ∀ n : ℕ, (2 : ℂ) • f (((2 : ℂ)⁻¹)^(n+1) • p) =
      f (((2 : ℂ)⁻¹)^n • p)) : f p = A p := by
  let d : ℂ := (2 : ℂ)⁻¹
  have hd : ‖d‖ < 1 := by norm_num [d,norm_inv]
  have hd₀ : d ≠ 0 := by norm_num [d]
  have scale (n : ℕ) : f (d^n • p) = d^n • f p := by
    induction n with
    | zero => rw [pow_zero,one_smul,one_smul]
    | succ n ih =>
      calc
        f (d^(n+1) • p) = d • f (d^n • p) := by
          rw [← step n]
          exact (inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) _).symm
        _ = d^(n+1) • f p := by rw [ih,pow_succ',mul_smul]
  have ht : Tendsto (fun n : ℕ => d^n • p) atTop (𝓝 (0 : V)) := by
    simpa only [zero_smul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hd).smul
        (tendsto_const_nhds (x := p))
  by_contra hne
  have hp : 0 < ‖f p - A p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ε := ‖f p - A p‖ / (‖p‖ + 1)
  have hden : 0 < ‖p‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hp hden
  have hlt : ε * ‖p‖ < ‖f p - A p‖ := by
    calc
      ε * ‖p‖ < ε * (‖p‖ + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) hε
      _ = ‖f p - A p‖ := div_mul_cancel₀ _ hden.ne'
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf
  have ho := Asymptotics.isLittleO_iff.mp hf
  have hb : ∀ᶠ y in 𝓝 (0 : V), ‖f y - A y‖ ≤ ε * ‖y‖ := by
    simpa only [zero_add,hzero,sub_zero] using (@ho ε hε)
  obtain ⟨n,hn⟩ := (ht.eventually hb).exists
  change ‖f (d^n • p) - A (d^n • p)‖ ≤ ε * ‖d^n • p‖ at hn
  rw [scale n,map_smul,← smul_sub,norm_smul,norm_smul,
    mul_left_comm ε] at hn
  have hpos : 0 < ‖d^n‖ := norm_pos_iff.mpr (pow_ne_zero n hd₀)
  exact (not_le_of_gt hlt) (le_of_mul_le_mul_left hn hpos)

/-- Li–Sheng, Proposition 5.28, construction of the exponential used in
Cartan multiplication. In a holomorphic chart linearizing squaring, the
product on every complex line is addition. Dyadic multiples commute by
being powers of a common root. The identity theorem then gives arbitrary
complex multiples, including lines of zero velocity. -/
theorem cartanLocalLineProduct (hG : IsComplexReductive E G)
    (e : OpenPartialHomeomorph E G) (hs : (0 : E) ∈ e.source)
    (hz : e 0 = 1)
    (hsq : ∀ᶠ x in 𝓝 (0 : E), e ((2 : ℂ) • x) = e x ^ 2)
    (hd : ∀ᶠ p in 𝓝 (0 : E × E), DifferentiableAt ℂ
      (fun q : E × E => e.symm (e q.1 * e q.2)) p) :
    ∃ r : ℝ, 0 < r ∧ ∀ (X : E) (s t : ℂ),
      ‖s • X‖ < r → ‖t • X‖ < r →
      e ((s + t) • X) = e (s • X) * e (t • X) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let m : E × E → E := fun p => e.symm (e p.1 * e p.2)
  have hm₀ : m 0 = 0 := by
    change e.symm (e 0 * e 0) = 0
    rw [hz,one_mul,← hz,e.left_inv hs]
  have dm : HasFDerivAt m (ContinuousLinearMap.fst ℂ E E +
      ContinuousLinearMap.snd ℂ E E) 0 := by
    apply cartanLocalProductDerivative m hd.self_of_nhds
    · filter_upwards [e.open_source.mem_nhds hs] with x hx
      change e.symm (e x * e 0) = x
      rw [hz,mul_one,e.left_inv hx]
    · filter_upwards [e.open_source.mem_nhds hs] with x hx
      change e.symm (e 0 * e x) = x
      rw [hz,one_mul,e.left_inv hx]
  have ht₀ : (1 : G) ∈ e.target := by
    rw [← hz]
    exact e.map_source hs
  have te : Tendsto e (𝓝 (0 : E)) (𝓝 (1 : G)) := by
    rw [← hz]
    exact e.continuousAt hs
  have tf : Tendsto (fun p : E × E => p.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have ts : Tendsto (fun p : E × E => p.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  have tp : Tendsto (fun p : E × E => (e p.1,e p.2))
      (𝓝 0) (𝓝 ((1 : G),1)) :=
    (te.comp tf).prodMk_nhds (te.comp ts)
  have tg : Tendsto (fun p : E × E => e p.1 * e p.2)
      (𝓝 0) (𝓝 (1 : G)) := by
    have tmul : Tendsto (fun p : G × G => p.1 * p.2)
        (𝓝 ((1 : G),1)) (𝓝 ((1 : G) * 1)) :=
      (hG.1 ((1 : G),1)).continuousAt
    rw [one_mul] at tmul
    exact tmul.comp tp
  have tm : Tendsto m (𝓝 0) (𝓝 0) := by
    rw [← hm₀]
    exact dm.continuousAt
  have t2m : Tendsto (fun p : E × E => (2 : ℂ) • m p)
      (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using
      (tendsto_const_nhds (x := (2 : ℂ))).smul tm
  have good : ∀ᶠ p in 𝓝 (0 : E × E),
      DifferentiableAt ℂ m p ∧ e (m p) = e p.1 * e p.2 ∧
      e ((2 : ℂ) • p.1) = e p.1 ^ 2 ∧
      (Commute (e p.1) (e p.2) →
        m ((2 : ℂ) • p) = (2 : ℂ) • m p) := by
    filter_upwards [hd,tg.eventually (e.open_target.mem_nhds ht₀),
      tf.eventually hsq,ts.eventually hsq,tm.eventually hsq,
      t2m.eventually (e.open_source.mem_nhds hs)] with p dp hp h₁ h₂ h₃ h₄
    have hrep : e (m p) = e p.1 * e p.2 := e.right_inv hp
    refine ⟨dp,hrep,h₁,?_⟩
    intro hc
    change e.symm (e ((2 : ℂ) • p.1) * e ((2 : ℂ) • p.2)) = _
    rw [h₁,h₂,← hc.mul_pow,← hrep,← h₃,e.left_inv h₄]
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp good
  have inside {x y : E} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
      (x,y) ∈ Metric.ball (0 : E × E) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt hx hy
  have hr₀ : ‖(0 : E)‖ < r := by simpa only [norm_zero] using hr
  have double (x : E) (hx : ‖x‖ < r) : e ((2 : ℂ) • x) = e x ^ 2 :=
    (hball (inside hx hr₀)).2.2.1
  let d : ℂ := (2 : ℂ)⁻¹
  have hd₀ : d ≠ 0 := by norm_num [d]
  have hdn : ‖d‖ < 1 := by norm_num [d,norm_inv]
  have shrink (x : E) (hx : ‖x‖ < r) (n : ℕ) : ‖d^n • x‖ < r := by
    have hn : ‖d^n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg d) hdn.le
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) hn) hx
  have cancel (n : ℕ) : (2 : ℂ) * d^(n+1) = d^n := by
    rw [pow_succ',← mul_assoc,
      show (2 : ℂ) * d = 1 from mul_inv_cancel₀ (by norm_num),one_mul]
  have commute (x : E) (hx : ‖x‖ < r) (n : ℕ) :
      Commute (e x) (e (d^n • x)) := by
    have powers (k : ℕ) : e x = e (d^k • x) ^ (2^k : ℕ) := by
      induction k with
      | zero => rw [pow_zero,pow_zero,one_smul,pow_one]
      | succ k ih =>
        have h := double _ (shrink x hx (k+1))
        rw [← mul_smul,cancel k] at h
        rw [pow_succ' (2 : ℕ) k,pow_mul,← h]
        exact ih
    rw [powers n]
    exact (Commute.refl _).pow_left _
  have dyadic (x : E) (hx : ‖x‖ < r) (n : ℕ) :
      m (x,d^n • x) = x + d^n • x := by
    let p : E × E := (x,d^n • x)
    change m p = (ContinuousLinearMap.fst ℂ E E +
      ContinuousLinearMap.snd ℂ E E) p
    apply cartanDyadicLinear m _ hm₀ dm p
    intro k
    have ha := shrink x hx (k+1)
    have hb := shrink (d^n • x) (shrink x hx n) (k+1)
    have hc : Commute (e (d^(k+1) • x))
        (e (d^(k+1) • (d^n • x))) := by
      rw [smul_comm (d^(k+1)) (d^n) x]
      exact commute _ ha n
    have h := (hball (inside ha hb)).2.2.2 hc
    change m ((2 : ℂ) • (d^(k+1) • p)) = (2 : ℂ) • m (d^(k+1) • p) at h
    rw [← mul_smul,cancel k] at h
    exact h.symm
  have line (x : E) (hx : ‖x‖ < r) (hne : x ≠ 0)
      (z : ℂ) (hz' : ‖z • x‖ < r) : m (x,z • x) = x + z • x := by
    let U := Metric.ball (0 : ℂ) (r / ‖x‖)
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hu : IsOpen U := Metric.isOpen_ball
    have hmem (w : ℂ) : w ∈ U ↔ ‖w • x‖ < r := by
      simp only [U,Metric.mem_ball,dist_zero_right,lt_div_iff₀ hxpos,norm_smul]
    have hzero : (0 : ℂ) ∈ U := Metric.mem_ball_self (div_pos hr hxpos)
    have ds (w : ℂ) : DifferentiableAt ℂ (fun a : ℂ => a • x) w :=
      ((hasDerivAt_id' w).smul_const x).differentiableAt
    have dc (w : ℂ) : DifferentiableAt ℂ (fun _ : ℂ => x) w :=
      differentiable_const x w
    have df : DifferentiableOn ℂ (fun w : ℂ => m (x,w • x)) U := by
      intro w hw
      have dp : DifferentiableAt ℂ (fun a : ℂ => (x,a • x)) w :=
        (dc w).prodMk (ds w)
      have dh : DifferentiableAt ℂ m (x,w • x) :=
        (hball (inside hx ((hmem w).mp hw))).1
      exact (dh.comp w dp).differentiableWithinAt
    have dg : DifferentiableOn ℂ (fun w : ℂ => x + w • x) U := by
      intro w _
      exact ((dc w).add (ds w)).differentiableWithinAt
    have hseq : Tendsto (fun n : ℕ => d^n) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hdn,?_⟩
      exact Eventually.of_forall fun n => show d^n ≠ 0 from pow_ne_zero n hd₀
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), m (x,w • x) = x + w • x := by
      intro h
      obtain ⟨n,hn⟩ := (hseq.eventually h).exists
      exact hn (dyadic x hx n)
    have heq : Set.EqOn (fun w : ℂ => m (x,w • x))
        (fun w : ℂ => x + w • x) U :=
      (df.analyticOnNhd hu).eqOn_of_preconnected_of_frequently_eq
        (dg.analyticOnNhd hu) (convex_ball (0 : ℂ) _).isPreconnected hzero hfreq
    exact heq ((hmem z).mpr hz')
  refine ⟨r,hr,?_⟩
  intro X s t h₁ h₂
  by_cases hs₀ : s = 0
  · rw [hs₀,zero_add,zero_smul,hz,one_mul]
  by_cases hx₀ : X = 0
  · rw [hx₀,smul_zero,smul_zero,smul_zero,hz,one_mul]
  have he : (t / s) • (s • X) = t • X := by
    rw [smul_smul,div_mul_cancel₀ _ hs₀]
  have hb : ‖(t / s) • (s • X)‖ < r := by rw [he]; exact h₂
  have ha := line (s • X) h₁ (smul_ne_zero hs₀ hx₀) (t / s) hb
  rw [he] at ha
  have hrep : e (m (s • X,t • X)) = e (s • X) * e (t • X) :=
    (hball (inside h₁ h₂)).2.1
  rw [add_smul,← ha,hrep]

end ComplexFiberBundle.Algebra.LieGroups

namespace ComplexFiberBundle.Algebra.LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]

private lemma cartanInverseVelocity
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,E) ∞ N]
    (f : M → N) (g : N → M) (x : M)
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id) (v : E) :
    chartD E E g (f x) (chartD E E f x v) = v := by
  have hc : chartD E E (g ∘ f) x v =
      chartD E E g (f x) (chartD E E f x v) := by
    unfold chartD
    rw [mfderiv_comp x hg hf]
    rfl
  have hi : chartD E E (g ∘ f) x = chartD E E (id : M → M) x := by
    unfold chartD
    apply Filter.EventuallyEq.mfderiv_eq
    exact he
  rw [← hc,hi]
  unfold chartD
  rw [mfderiv_id]
  rfl

/-- Restrict mutually inverse germs to open sets while retaining the
specified functions everywhere, in particular the global exponential. -/
private lemma cartanGermChart (f : E → G) (l : G → E)
    (hf : Continuous f) (hz : f 0 = 1)
    (hl : ∀ᶠ x in 𝓝 (0 : E), l (f x) = x)
    (hr : ∀ᶠ y in 𝓝 (1 : G), f (l y) = y ∧ ContinuousAt l y) :
    ∃ e : OpenPartialHomeomorph E G, (0 : E) ∈ e.source ∧
      (e : E → G) = f ∧ (e.symm : G → E) = l := by
  let U := interior {x : E | l (f x) = x}
  let V := interior {y : G | f (l y) = y ∧ ContinuousAt l y}
  have hu : IsOpen U := isOpen_interior
  have hv : IsOpen V := isOpen_interior
  have hu₀ : (0 : E) ∈ U := mem_interior_iff_mem_nhds.mpr hl
  have hv₁ : (1 : G) ∈ V := mem_interior_iff_mem_nhds.mpr hr
  have left (x : E) (hx : x ∈ U) : l (f x) = x := interior_subset hx
  have right (y : G) (hy : y ∈ V) : f (l y) = y ∧ ContinuousAt l y :=
    interior_subset hy
  have ht : IsOpen (V ∩ l ⁻¹' U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [hv.mem_nhds hy.1,
      (right y hy.1).2.eventually (hu.mem_nhds hy.2)] with z hz' hz''
    exact ⟨hz',hz''⟩
  let e : OpenPartialHomeomorph E G :=
    { toFun := f
      invFun := l
      source := U ∩ f ⁻¹' V
      target := V ∩ l ⁻¹' U
      map_source' := by
        intro x hx
        refine ⟨hx.2,?_⟩
        change l (f x) ∈ U
        rw [left x hx.1]
        exact hx.1
      map_target' := by
        intro y hy
        refine ⟨hy.2,?_⟩
        change f (l y) ∈ V
        rw [(right y hy.1).1]
        exact hy.1
      left_inv' := fun x hx => left x hx.1
      right_inv' := fun y hy => (right y hy.1).1
      open_source := hu.inter (hv.preimage hf)
      open_target := ht
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := fun y hy => (right y hy.1).2.continuousWithinAt }
  refine ⟨e,⟨hu₀,?_⟩,rfl,rfl⟩
  change f 0 ∈ V
  rw [hz]
  exact hv₁

/-- Li–Sheng, proof of Proposition 5.28. A holomorphic chart conjugating
squaring to doubling yields a global exponential with its original tangent
normalization. The inverse differential corrects the initial choice of
chart. The graph assertion identifies the result with the one-parameter
subgroups used to define the compact Lie algebra. -/
theorem cartanGlobalExponentialOfSquareChart (hG : IsComplexReductive E G)
    (e : OpenPartialHomeomorph E G) (hs : (0 : E) ∈ e.source)
    (hz : e 0 = 1)
    (de : ∀ᶠ x in 𝓝 (0 : E), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e x)
    (di : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm y)
    (hsq : ∀ᶠ x in 𝓝 (0 : E), e ((2 : ℂ) • x) = e x ^ 2) :
    ∃ q : OpenPartialHomeomorph E G,
      (0 : E) ∈ q.source ∧ q 0 = 1 ∧
      MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) q ∧
      (∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) q.symm y) ∧
      (∀ (X : E) (s t : ℂ), q ((s+t) • X) = q (s • X) * q (t • X)) ∧
      (∀ X : E, chartD E E q 0 X = X) ∧
      ∀ (X : E) (g : G), ExpGraph E G X g ↔ q X = g := by
  have ht : (1 : G) ∈ e.target := by
    rw [← hz]
    exact e.map_source hs
  have iz : e.symm 1 = 0 := by rw [← hz,e.left_inv hs]
  let b : E × E → G := fun p => e p.1 * e p.2
  have tf : Tendsto (fun p : E × E => p.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have ts : Tendsto (fun p : E × E => p.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  have db : ∀ᶠ p in 𝓝 (0 : E × E),
      MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) b p := by
    filter_upwards [tf.eventually de,ts.eventually de] with p h₁ h₂
    have df : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun a : E × E => a.1) p :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
    have ds : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun a : E × E => a.2) p :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
    exact (hG.1 (e p.1,e p.2)).comp p ((h₁.comp p df).prodMk (h₂.comp p ds))
  have bz : b 0 = 1 := by
    change e 0 * e 0 = 1
    rw [hz,one_mul]
  have tb : Tendsto b (𝓝 0) (𝓝 1) := by
    rw [← bz]
    exact db.self_of_nhds.continuousAt
  have dm : ∀ᶠ p in 𝓝 (0 : E × E), DifferentiableAt ℂ
      (fun a : E × E => e.symm (e a.1 * e a.2)) p := by
    filter_upwards [db,tb.eventually di] with p hp hq
    exact mdifferentiableAt_iff_differentiableAt.mp (hq.comp p hp)
  obtain ⟨r,hr,hadd⟩ := cartanLocalLineProduct hG e hs hz hsq dm
  obtain ⟨s,hs',hds⟩ := Metric.mem_nhds_iff.mp de
  let R := min r s
  have hR : 0 < R := lt_min hr hs'
  have hdR (X : E) (hx : ‖X‖ < R) :
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e X := by
    apply hds
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_lt_of_le hx (min_le_right r s)
  have haR (X : E) (u v : ℂ) (hu : ‖u • X‖ < R) (hv : ‖v • X‖ < R) :
      e ((u+v) • X) = e (u • X) * e (v • X) :=
    hadd X u v (lt_of_lt_of_le hu (min_le_left r s))
      (lt_of_lt_of_le hv (min_le_left r s))
  obtain ⟨H,hHe,dH,hH₀,hHa,hgraph⟩ :=
    cartanExtendExponentialGerm hG e R hR hz hdR haR
  have hlocal : H =ᶠ[𝓝 (0 : E)] e := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hR] with x hx
    exact hHe x (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  let A : E →L[ℂ] E := chartD E E e 0
  let B : E →L[ℂ] E := chartD E E e.symm 1
  have ab (X : E) : A (B X) = X := by
    have hde : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e (e.symm 1) := by
      rw [iz]
      exact de.self_of_nhds
    have hi : (e : E → G) ∘ e.symm =ᶠ[𝓝 (1 : G)] id := by
      filter_upwards [e.open_target.mem_nhds ht] with y hy
      exact e.right_inv hy
    have h := cartanInverseVelocity e.symm e (1 : G) di.self_of_nhds hde hi X
    rw [iz] at h
    exact h
  have ba (X : E) : B (A X) = X := by
    have hdi : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm (e 0) := by
      rw [hz]
      exact di.self_of_nhds
    have hi : (e.symm : G → E) ∘ e =ᶠ[𝓝 (0 : E)] id := by
      filter_upwards [e.open_source.mem_nhds hs] with x hx
      exact e.left_inv hx
    have h := cartanInverseVelocity e e.symm (0 : E) de.self_of_nhds hdi hi X
    rw [hz] at h
    exact h
  let F : E → G := fun X => H (B X)
  let l : G → E := fun y => A (e.symm y)
  have dB (X : E) : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) B X :=
    mdifferentiableAt_iff_differentiableAt.mpr B.differentiableAt
  have dF : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) F :=
    fun X => (dH (B X)).comp X (dB X)
  have dl : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) l y := by
    filter_upwards [di] with y hy
    have dA : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) A (e.symm y) :=
      mdifferentiableAt_iff_differentiableAt.mpr A.differentiableAt
    exact dA.comp y hy
  have fz : F 0 = 1 := by
    change H (B 0) = 1
    rw [map_zero,hH₀]
  have tB : Tendsto B (𝓝 (0 : E)) (𝓝 (0 : E)) := by
    simpa only [map_zero] using B.continuous.continuousAt.tendsto (x := (0 : E))
  have ti : Tendsto e.symm (𝓝 (1 : G)) (𝓝 (0 : E)) := by
    rw [← iz]
    exact e.continuousAt_symm ht
  have hl : ∀ᶠ x in 𝓝 (0 : E), l (F x) = x := by
    filter_upwards [tB.eventually hlocal,tB.eventually
      (e.open_source.mem_nhds hs)] with x hx hy
    change A (e.symm (H (B x))) = x
    rw [hx,e.left_inv hy,ab]
  have hright : ∀ᶠ y in 𝓝 (1 : G), F (l y) = y ∧ ContinuousAt l y := by
    filter_upwards [ti.eventually hlocal,e.open_target.mem_nhds ht,dl]
      with y hy hy' hdy
    refine ⟨?_,hdy.continuousAt⟩
    change H (B (A (e.symm y))) = y
    rw [ba,hy,e.right_inv hy']
  obtain ⟨q,hq,hqF,hql⟩ := cartanGermChart F l dF.continuous fz hl hright
  refine ⟨q,hq,?_⟩
  rw [hqF,hql]
  refine ⟨fz,dF,dl,?_,?_,?_⟩
  · intro X u v
    change H (B ((u+v) • X)) = H (B (u • X)) * H (B (v • X))
    rw [map_smul,map_smul,map_smul,hHa]
  · intro X
    have heq : F =ᶠ[𝓝 (0 : E)] (e : E → G) ∘ B := by
      filter_upwards [tB.eventually hlocal] with x hx
      exact hx
    have he : chartD E E F 0 = chartD E E ((e : E → G) ∘ B) 0 := by
      unfold chartD
      apply Filter.EventuallyEq.mfderiv_eq
      exact heq
    have hde : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e (B 0) := by
      rw [map_zero]
      exact de.self_of_nhds
    have hc : chartD E E ((e : E → G) ∘ B) 0 X =
        chartD E E e (B 0) (chartD E E B 0 X) := by
      unfold chartD
      rw [mfderiv_comp (0 : E) hde (dB 0)]
      rfl
    have hb : chartD E E B 0 X = B X := by
      unfold chartD
      rw [mfderiv_eq_fderiv,B.hasFDerivAt.fderiv]
      rfl
    rw [he,hc,map_zero,hb]
    exact ab X
  · intro X g
    have hX : ExpGraph E G X (F X) := by
      have h := hgraph (B X)
      change ExpGraph E G (A (B X)) (F X) at h
      rwa [ab] at h
    constructor
    · rintro ⟨c,hc,ec⟩
      obtain ⟨d,hd,ed⟩ := hX
      exact ed.symm.trans ((ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential.generatingLinesUnique hG.1 hG.2.1 hd hc 1).trans ec)
    · intro he
      rw [← he]
      exact hX

end ComplexFiberBundle.Algebra.LieGroups

namespace ComplexFiberBundle.Algebra.LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

/-- A differentiable derivative at the origin bounds the quadratic
remainder on a sufficiently small ball. -/
private lemma cartanQuadraticRemainder (f : E → E) (A : E →L[ℂ] E)
    (hz : f 0 = 0) (ha : HasFDerivAt f A 0)
    (hd : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ f x)
    (h₂ : DifferentiableAt ℂ (fderiv ℂ f) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 (0 : E), ‖f x - A x‖ ≤ C * ‖x‖^2 := by
  let B := fderiv ℂ (fderiv ℂ f) 0
  let C := 1 + ‖B‖
  have hC : 0 ≤ C := by unfold C; positivity
  have hb : HasFDerivAt (fderiv ℂ f) B 0 := h₂.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hb
  have ho := Asymptotics.isLittleO_iff.mp hb
  have hsmall : ∀ᶠ y in 𝓝 (0 : E),
      ‖fderiv ℂ f y - A - B y‖ ≤ ‖y‖ := by
    simpa only [zero_add,ha.fderiv,one_mul] using (@ho 1 zero_lt_one)
  have hbound : ∀ᶠ y in 𝓝 (0 : E),
      DifferentiableAt ℂ f y ∧ ‖fderiv ℂ f y - A‖ ≤ C * ‖y‖ := by
    filter_upwards [hd,hsmall] with y hy he
    refine ⟨hy,?_⟩
    calc
      ‖fderiv ℂ f y - A‖ ≤ ‖fderiv ℂ f y - A - B y‖ + ‖B y‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ ‖y‖ + ‖B‖ * ‖y‖ := add_le_add he (B.le_opNorm y)
      _ = C * ‖y‖ := by unfold C; ring
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hbound
  refine ⟨C,hC,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  have hx' : ‖x‖ < r := by
    simpa only [Metric.mem_ball,dist_zero_right] using hx
  let S := Metric.closedBall (0 : E) ‖x‖
  let g : E → E := fun y => f y - A y
  let D : E → E →L[ℝ] E := fun y => (fderiv ℂ f y - A).restrictScalars ℝ
  have inside (y : E) (hy : y ∈ S) :
      DifferentiableAt ℂ f y ∧ ‖fderiv ℂ f y - A‖ ≤ C * ‖y‖ := by
    apply hball
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hx')
  have dg (y : E) (hy : y ∈ S) : HasFDerivWithinAt g (D y) S y := by
    have h := (inside y hy).1.hasFDerivAt.sub A.hasFDerivAt
    exact (h.restrictScalars ℝ).hasFDerivWithinAt
  have bd (y : E) (hy : y ∈ S) : ‖D y‖ ≤ C * ‖x‖ := by
    have hle : ‖y‖ ≤ ‖x‖ := by
      simpa only [S,Metric.mem_closedBall,dist_zero_right] using hy
    change ‖(fderiv ℂ f y - A).restrictScalars ℝ‖ ≤ _
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact (inside y hy).2.trans (mul_le_mul_of_nonneg_left hle hC)
  have h₀ : (0 : E) ∈ S := Metric.mem_closedBall_self (norm_nonneg x)
  have h₁ : x ∈ S := by
    simp only [S,Metric.mem_closedBall,dist_zero_right,le_refl]
  have cv : Convex ℝ S := convex_closedBall _ _
  have h := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le dg bd h₀ h₁
  simpa only [g,hz,map_zero,sub_zero,pow_two,mul_assoc] using h

/-- Li–Sheng, Proposition 5.28, local logarithm for the Cartan product.
The local inverse of squaring contracts a small ball. Its normalized
iterates are holomorphic there and converge uniformly to a map which
conjugates squaring to doubling and has identity differential at zero. -/
theorem cartanRootApproximants (s u : E → E)
    (sz : s 0 = 0) (uz : u 0 = 0)
    (ds : HasFDerivAt s ((2 : ℂ) • ContinuousLinearMap.id ℂ E) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ s x)
    (hs₂ : DifferentiableAt ℂ (fderiv ℂ s) 0)
    (hu : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ u x)
    (left : ∀ᶠ x in 𝓝 (0 : E), u (s x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : E), s (u x) = x) :
    ∃ (r : ℝ) (l : E → E), 0 < r ∧ l 0 = 0 ∧
      HasFDerivAt l (ContinuousLinearMap.id ℂ E) 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), l (s x) = (2 : ℂ) • l x) ∧
      (∀ n : ℕ, DifferentiableOn ℂ (fun x : E => (2 : ℂ)^n • u^[n] x)
        (Metric.ball (0 : E) r)) ∧
      TendstoUniformlyOn (fun (n : ℕ) (x : E) => (2 : ℂ)^n • u^[n] x)
        l atTop (Metric.ball (0 : E) r) := by
  obtain ⟨C,hC,hrem⟩ := cartanQuadraticRemainder s _ sz ds hs hs₂
  have tu : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa only [uz] using hu.self_of_nhds.continuousAt.tendsto
  have ts : Tendsto s (𝓝 0) (𝓝 0) := by
    simpa only [sz] using ds.continuousAt.tendsto
  have tc : Tendsto (fun x : E => C * ‖u x‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using (tendsto_const_nhds (x := C)).mul tu.norm
  have good : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ u x ∧
      ‖u x‖ ≤ (3/5 : ℝ) * ‖x‖ ∧
      ‖(2 : ℂ) • u x - x‖ ≤ C * ‖x‖^2 := by
    filter_upwards [hu,right,tu.eventually hrem,
      tc.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/3))]
      with x hx hr he hc
    change ‖s (u x) - (2 : ℂ) • u x‖ ≤ C * ‖u x‖^2 at he
    rw [hr,norm_sub_rev] at he
    have hc' : C * ‖u x‖ < (1/3 : ℝ) := hc
    have hsmall : C * ‖u x‖^2 ≤ (1/3 : ℝ) * ‖u x‖ := by
      rw [pow_two,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc'.le (norm_nonneg _)
    have hnorm : 2 * ‖u x‖ ≤ ‖(2 : ℂ) • u x - x‖ + ‖x‖ := by
      have h := norm_le_norm_sub_add ((2 : ℂ) • u x) x
      rw [norm_smul,show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at h
      exact h
    have hcontract : ‖u x‖ ≤ (3/5 : ℝ) * ‖x‖ := by
      linarith [he,hsmall,hnorm]
    have hle : ‖u x‖ ≤ ‖x‖ := by linarith [norm_nonneg x]
    exact ⟨hx,hcontract,he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hle 2) hC)⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp good
  have mem (x : E) (hx : ‖x‖ < r) : x ∈ Metric.ball (0 : E) r := by
    simpa only [Metric.mem_ball,dist_zero_right] using hx
  have contract (x : E) (hx : ‖x‖ < r) : ‖u x‖ ≤ (3/5 : ℝ) * ‖x‖ :=
    (hball (mem x hx)).2.1
  have err (x : E) (hx : ‖x‖ < r) : ‖(2 : ℂ) • u x - x‖ ≤ C * ‖x‖^2 :=
    (hball (mem x hx)).2.2
  obtain ⟨l,lz,dl,hl,_,ht⟩ := cartanRootLinearization u r C hr hC contract err
  refine ⟨r,l,hr,lz,dl,?_,?_,ht⟩
  · filter_upwards [left,ts.eventually (Metric.ball_mem_nhds (0 : E) hr)]
      with x hx hy
    have h := hl (s x) (by simpa only [Metric.mem_ball,dist_zero_right] using hy)
    rw [hx] at h
    exact h.symm
  · have iter (n : ℕ) (x : E) (hx : ‖x‖ < r) :
        ‖u^[n] x‖ < r ∧ DifferentiableAt ℂ (u^[n]) x := by
      induction n with
      | zero => exact ⟨hx,differentiableAt_id⟩
      | succ n ih =>
        rw [Function.iterate_succ']
        refine ⟨?_,(hball (mem _ ih.1)).1.comp x ih.2⟩
        change ‖u (u^[n] x)‖ < r
        linarith [contract _ ih.1,norm_nonneg (u^[n] x),ih.1]
    intro n x hx
    have hx' : ‖x‖ < r := by
      simpa only [Metric.mem_ball,dist_zero_right] using hx
    exact ((iter n x hx').2.const_smul ((2 : ℂ)^n)).differentiableWithinAt

end ComplexFiberBundle.Algebra.LieGroups

namespace ComplexFiberBundle.Algebra.LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]

open Complex in
/-- The one-variable Cauchy estimate on the complex lines through x
bounds the full operator norm, including when the model space is zero. -/
private lemma cartanCauchyBound (f : E → V) (x : E) (r ε : ℝ)
    (hr : 0 < r) (hε : 0 ≤ ε)
    (hd : ∀ y ∈ Metric.closedBall x r, DifferentiableAt ℂ f y)
    (hb : ∀ y ∈ Metric.closedBall x r, ‖f y‖ ≤ ε * r) :
    ‖fderiv ℂ f x‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro v
  by_cases hv : v = 0
  · simp only [hv,map_zero,norm_zero,mul_zero,le_refl]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R := r / ‖v‖
  have hR : 0 < R := div_pos hr hp
  let g : ℂ → E := fun z => x + z • v
  have gz : g 0 = x := by simp only [g,zero_smul,add_zero]
  have dg (z : ℂ) : HasDerivAt g v z := by
    simpa only [one_smul] using ((hasDerivAt_id' z).smul_const v).const_add x
  have inside (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
      g z ∈ Metric.closedBall x r := by
    have hz' : ‖z‖ ≤ R := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    change ‖x + z • v - x‖ ≤ r
    rw [add_sub_cancel_left,norm_smul]
    exact (le_div_iff₀ hp).mp hz'
  have df : DifferentiableOn ℂ (f ∘ g) (Metric.closedBall (0 : ℂ) R) := by
    intro z hz
    exact ((hd _ (inside z hz)).comp z (dg z).differentiableAt).differentiableWithinAt
  have hdx : HasFDerivAt f (fderiv ℂ f x) (g 0) := by
    rw [gz]
    exact (hd x (Metric.mem_closedBall_self hr.le)).hasFDerivAt
  have hder : HasDerivAt (f ∘ g) (fderiv ℂ f x v) 0 :=
    hdx.comp_hasDerivAt 0 (dg 0)
  have hc : ‖deriv (f ∘ g) 0‖ ≤ (ε * r) / R :=
    norm_deriv_le_of_forall_mem_sphere_norm_le hR
      (df.diffContOnCl_ball (fun _ hz => hz))
      (fun z hz => hb _ (inside z (Metric.sphere_subset_closedBall hz)))
  rw [hder.deriv] at hc
  apply hc.trans
  rw [div_le_iff₀ hR,mul_assoc,mul_comm ‖v‖,show R * ‖v‖ = r from
    div_mul_cancel₀ r hp.ne']

/-- Uniform limits of holomorphic maps on an open set are holomorphic.
Cauchy estimates give uniform control of derivative differences on a
smaller ball. The real mean value inequality then controls increments. -/
private lemma cartanHolomorphicLimit (s : Set E) (hs : IsOpen s)
    (F : ℕ → E → V) (f : E → V)
    (hd : ∀ n : ℕ, DifferentiableOn ℂ (F n) s)
    (ht : TendstoUniformlyOn F f atTop s) : DifferentiableOn ℂ f s := by
  intro x hx
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let R := r / 3
  have hR : 0 < R := by unfold R; positivity
  let S := Metric.closedBall x R
  have hxS : x ∈ S := Metric.mem_closedBall_self hR.le
  have inside (y : E) (hy : y ∈ S) (z : E)
      (hz : z ∈ Metric.closedBall y R) : z ∈ s := by
    apply hball
    rw [Metric.mem_ball]
    have h₁ : dist y x ≤ R := Metric.mem_closedBall.mp hy
    have h₂ : dist z y ≤ R := Metric.mem_closedBall.mp hz
    have h₃ : R + R < r := by unfold R; linarith
    exact lt_of_le_of_lt ((dist_triangle z y x).trans (add_le_add h₂ h₁)) h₃
  have sub : S ⊆ s := fun y hy => inside y hy y (Metric.mem_closedBall_self hR.le)
  let D := fun (n : ℕ) (y : E) => fderiv ℂ (F n) y
  have df (n : ℕ) (y : E) (hy : y ∈ s) : HasFDerivAt (F n) (D n y) y :=
    ((hd n).differentiableAt (hs.mem_nhds hy)).hasFDerivAt
  have bound (δ : ℝ) (hδ : 0 < δ) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ S, ‖D n y - D m y‖ ≤ δ := by
    have he : 0 < δ * R / 2 := by positivity
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp ht) _ he)
    have close (k : ℕ) (hk : N ≤ k) (z : E) (hz : z ∈ s) :
        dist (F k z) (f z) < δ * R / 2 := by
      have h := hN k hk z hz
      first
      | exact h
      | exact (dist_comm (F k z) (f z)).trans_lt h
    refine ⟨N,?_⟩
    intro n hn m hm y hy
    have hnm := (df n y (sub hy)).sub (df m y (sub hy))
    rw [← hnm.fderiv]
    apply cartanCauchyBound _ y R δ hR hδ.le
    · intro z hz
      have hzs := inside y hy z hz
      exact ((df n z hzs).sub (df m z hzs)).differentiableAt
    · intro z hz
      have hzs := inside y hy z hz
      change ‖F n z - F m z‖ ≤ δ * R
      rw [← dist_eq_norm]
      have h₁ := close n hn z hzs
      have h₂ := close m hm z hzs
      rw [dist_comm (F m z) (f z)] at h₂
      linarith [dist_triangle (F n z) (f z) (F m z)]
  have hc : CauchySeq (fun n : ℕ => D n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := bound (ε / 2) (half_pos hε)
    refine ⟨N,?_⟩
    intro n hn m hm
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hN n hn m hm x hxS) (half_lt_self hε)
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete hc
  have point (y : E) (hy : y ∈ s) :
      Tendsto (fun n => F n y) atTop (𝓝 (f y)) := ht.tendsto_at hy
  have deriv : HasFDerivAt f A x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    let δ := ε / 3
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨N,hN⟩ := bound δ hδ
    obtain ⟨n,hn,ha⟩ := ((eventually_ge_atTop N).and
      (hA.eventually (Metric.ball_mem_nhds A hδ))).exists
    have hnear : ‖D n x - A‖ ≤ δ := by
      have h : dist (D n x) A < δ := Metric.mem_ball.mp ha
      rw [dist_eq_norm] at h
      exact h.le
    have inc (y : E) (hy : y ∈ S) :
        ‖(F n y - f y) - (F n x - f x)‖ ≤ δ * ‖y - x‖ := by
      have ty := (tendsto_const_nhds (x := F n y)).sub (point y (sub hy))
      have tx := (tendsto_const_nhds (x := F n x)).sub (point x hx)
      apply le_of_tendsto (ty.sub tx).norm
      filter_upwards [eventually_ge_atTop N] with m hm
      let g : E → V := fun z => F n z - F m z
      let B : E → E →L[ℝ] V := fun z => (D n z - D m z).restrictScalars ℝ
      have dg (z : E) (hz : z ∈ S) : HasFDerivWithinAt g (B z) S z :=
        (((df n z (sub hz)).sub (df m z (sub hz))).restrictScalars ℝ).hasFDerivWithinAt
      have db (z : E) (hz : z ∈ S) : ‖B z‖ ≤ δ := by
        change ‖(D n z - D m z).restrictScalars ℝ‖ ≤ δ
        rw [ContinuousLinearMap.norm_restrictScalars]
        exact hN n hn m hm z hz
      have cv : Convex ℝ S := convex_closedBall _ _
      exact cv.norm_image_sub_le_of_norm_hasFDerivWithin_le dg db hxS hy
    have dn := df n x hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at dn
    have ho := Asymptotics.isLittleO_iff.mp dn
    filter_upwards [@ho δ hδ,Metric.ball_mem_nhds (0 : E) hR] with h hh hb
    have hhR : ‖h‖ < R := by
      simpa only [Metric.mem_ball,dist_zero_right] using hb
    have hmem : x + h ∈ S := by
      rw [show S = Metric.closedBall x R from rfl,Metric.mem_closedBall,
        dist_eq_norm,add_sub_cancel_left]
      exact hhR.le
    have hi := inc (x+h) hmem
    rw [add_sub_cancel_left] at hi
    have hop : ‖(D n x - A) h‖ ≤ δ * ‖h‖ :=
      ((D n x - A).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right hnear (norm_nonneg h))
    let a := F n (x+h) - F n x - D n x h
    let b := (F n (x+h) - f (x+h)) - (F n x - f x)
    let c := (D n x - A) h
    have he : f (x+h) - f x - A h = a - b + c := by
      unfold a b c
      rw [ContinuousLinearMap.sub_apply]
      abel
    rw [he]
    calc
      ‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖ := norm_add_le _ _
      _ ≤ (‖a‖ + ‖b‖) + ‖c‖ := add_le_add_left (norm_sub_le _ _) _
      _ ≤ (δ * ‖h‖ + δ * ‖h‖) + δ * ‖h‖ :=
        add_le_add (add_le_add hh hi) hop
      _ = ε * ‖h‖ := by unfold δ; ring
  exact deriv.differentiableAt.differentiableWithinAt

/-- Li–Sheng, proof of Proposition 5.28. The normalized iterates of the
local square root give a holomorphic logarithm near the identity. Its
differential is the identity and it intertwines squaring with doubling. -/
theorem cartanRootLogarithm (s u : E → E)
    (sz : s 0 = 0) (uz : u 0 = 0)
    (ds : HasFDerivAt s ((2 : ℂ) • ContinuousLinearMap.id ℂ E) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ s x)
    (hs₂ : DifferentiableAt ℂ (fderiv ℂ s) 0)
    (hu : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ u x)
    (left : ∀ᶠ x in 𝓝 (0 : E), u (s x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : E), s (u x) = x) :
    ∃ l : E → E, l 0 = 0 ∧
      HasFDerivAt l (ContinuousLinearMap.id ℂ E) 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ l x) ∧
      ∀ᶠ x in 𝓝 (0 : E), l (s x) = (2 : ℂ) • l x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨r,l,hr,lz,dl,he,hd,ht⟩ :=
    cartanRootApproximants s u sz uz ds hs hs₂ hu left right
  have hl := cartanHolomorphicLimit (Metric.ball (0 : E) r)
    Metric.isOpen_ball (fun (n : ℕ) (x : E) => (2 : ℂ)^n • u^[n] x) l hd ht
  refine ⟨l,lz,dl,?_,he⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  exact hl.differentiableAt (Metric.isOpen_ball.mem_nhds hx)

end ComplexFiberBundle.Algebra.LieGroups

noncomputable section

open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank

namespace ComplexFiberBundle.Algebra.LieGroups

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]

private theorem scalarChart (f : E → E) (fz : f 0 = 0)
    (r : ℂ) (hr : r ≠ 0)
    (df : HasFDerivAt f (r • ContinuousLinearMap.id ℂ E) 0)
    (hf : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ f x) :
    ∃ a : OpenPartialHomeomorph E E, (a : E → E) = f ∧ 0 ∈ a.source ∧
      a.symm 0 = 0 ∧ ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℂ a.symm y := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨U,hU,op,h0⟩ := mem_nhds_iff.mp hf
  have reg : ContDiffAt ℂ 1 f 0 := by
    have hol : DifferentiableOn ℂ f U := fun x hx =>
      (show DifferentiableAt ℂ f x from hU hx).differentiableWithinAt
    exact ((differentiableOn_contDiffOn_complex op hol).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt (op.mem_nhds h0)
  let R : E ≃L[ℂ] E :=
    { toFun := fun x => r • x
      invFun := fun y => r⁻¹ • y
      map_add' := fun x y => smul_add r x y
      map_smul' := fun c x => smul_comm r c x
      left_inv := fun x => inv_smul_smul₀ hr x
      right_inv := fun x => smul_inv_smul₀ hr x
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have dR : HasFDerivAt f (R : E →L[ℂ] E) 0 := df
  let a := ContDiffAt.toOpenPartialHomeomorph f reg dR (by simp)
  have ha : 0 ∈ a.source := reg.mem_toOpenPartialHomeomorph_source dR (by simp)
  have inv : ContDiffAt ℂ 1 a.symm (f 0) := reg.to_localInverse dR (by simp)
  rw [fz] at inv
  have left : a.symm (f 0) = 0 := a.left_inv ha
  rw [fz] at left
  refine ⟨a,rfl,ha,left,?_⟩
  filter_upwards [inv.eventually (by simp)] with x hx
  exact hx.differentiableAt (by simp)

private theorem linearizeSquare (s : E → E) (sz : s 0 = 0)
    (ds : HasFDerivAt s ((2 : ℂ) • ContinuousLinearMap.id ℂ E) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ s x) :
    ∃ l : OpenPartialHomeomorph E E, 0 ∈ l.source ∧ l 0 = 0 ∧ l.symm 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ l x) ∧
      (∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ l.symm x) ∧
      ∀ᶠ x in 𝓝 (0 : E), l (s x) = (2 : ℂ) • l x := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨a,ha,ha₀,ha',da⟩ := scalarChart s sz 2 (by norm_num) ds hs
  have haT : 0 ∈ a.target := by simpa [ha,sz] using a.map_source ha₀
  have left : ∀ᶠ x in 𝓝 (0 : E), a.symm (s x) = x := by
    filter_upwards [a.open_source.mem_nhds ha₀] with x hx
    rw [← ha]; exact a.left_inv hx
  have right : ∀ᶠ x in 𝓝 (0 : E), s (a.symm x) = x := by
    filter_upwards [a.open_target.mem_nhds haT] with x hx
    rw [← ha]; exact a.right_inv hx
  obtain ⟨l,lz,dl,hl,eq⟩ :=
    cartanRootLogarithm s a.symm sz ha' ds hs (differentiableAt_jacobian hs) da left right
  obtain ⟨b,hb,hb₀,hb',db⟩ := scalarChart l lz 1 one_ne_zero (by rw [one_smul]; exact dl) hl
  exact ⟨b,hb₀,by rw [hb,lz],hb',by rw [hb]; exact hl,db,by rw [hb]; exact eq⟩

/-- Join the canonical product germ, the locally uniform root limit
and extension by powers. In particular the exponential appearing in
the one-parameter subgroup definition is holomorphic on all of E. -/
theorem canonicalCartanExponential (hG : IsComplexReductive E G) :
    ∃ q : OpenPartialHomeomorph E G,
      (0 : E) ∈ q.source ∧ q 0 = 1 ∧
      MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) q ∧
      (∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) q.symm y) ∧
      (∀ (X : E) (s t : ℂ), q ((s+t) • X) = q (s • X) * q (t • X)) ∧
      (∀ X : E, chartD E E q 0 X = X) ∧
      ∀ (X : E) (g : G), ExpGraph E G X g ↔ q X = g := by
  obtain ⟨e,he,ez,de,di,dm,dm₀⟩ := cartanLocalProductCoordinates hG
  let m := fun p : E × E => e (e.symm p.1 * e.symm p.2)
  let s := fun x : E => m (x,x)
  have iz : e.symm 0 = 1 := by rw [← ez,e.left_inv he]
  have ht : 0 ∈ e.target := by rw [← ez]; exact e.map_source he
  have sz : s 0 = 0 := by simp only [s,m,iz,one_mul,ez]
  have ds : HasFDerivAt s ((2 : ℂ) • ContinuousLinearMap.id ℂ E) 0 := by
    have δ := (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
    refine (dm₀.comp (f := fun x => (x,x)) (0 : E) δ).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    exact (two_smul ℂ u).symm
  have hs : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ s x := by
    have t : Tendsto (fun x : E => (x,x)) (𝓝 0) (𝓝 (0 : E × E)) :=
      continuousAt_id.prodMk_nhds continuousAt_id
    filter_upwards [t.eventually dm] with x hx
    exact hx.comp (f := fun x => (x,x)) x (differentiableAt_id.prodMk differentiableAt_id)
  obtain ⟨l,hl,lz,li,dl,dl',eq⟩ := linearizeSquare s sz ds hs
  have lt : 0 ∈ l.target := by rw [← lz]; exact l.map_source hl
  have tli : Tendsto l.symm (𝓝 0) (𝓝 0) := by
    simpa only [li] using (l.symm.continuousAt lt).tendsto
  have te : Tendsto e (𝓝 1) (𝓝 0) := by
    simpa only [ez] using (e.continuousAt he).tendsto
  have ts : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [sz] using ds.continuousAt.tendsto
  let b := fun x : E => e.symm x * e.symm x
  have tb : Tendsto b (𝓝 0) (𝓝 1) := by
    have diff := (hG.1 (e.symm 0,e.symm 0)).comp (0 : E)
      (di.self_of_nhds.prodMk di.self_of_nhds)
    have c : ContinuousAt b 0 := diff.continuousAt
    simpa only [b,iz,one_mul] using c.tendsto
  refine cartanGlobalExponentialOfSquareChart hG (l.symm.trans e.symm)
    ⟨lt,by change l.symm 0 ∈ e.target; rw [li]; exact ht⟩
    (by rw [OpenPartialHomeomorph.trans_apply,li,iz]) ?_ ?_ ?_
  · filter_upwards [tli.eventually di,dl'] with x hx dx
    exact hx.comp x (mdifferentiableAt_iff_differentiableAt.mpr dx)
  · filter_upwards [te.eventually dl,de] with x hx dx
    exact (mdifferentiableAt_iff_differentiableAt.mpr hx).comp x dx
  · filter_upwards [l.open_target.mem_nhds lt,tli.eventually eq,
      tli.eventually (ts.eventually (l.open_source.mem_nhds hl)),
      tli.eventually (tb.eventually (e.open_source.mem_nhds he))] with x hx hx' hs' hb'
    rw [l.right_inv hx] at hx'
    rw [OpenPartialHomeomorph.trans_apply,OpenPartialHomeomorph.trans_apply,
      ← hx',l.left_inv hs',sq]
    exact e.left_inv hb'

/-- Compatibility with the normalized chart used in the Cartan product
rank calculation. No existence of an exponential chart is assumed. -/
theorem cartanExpChart (hG : IsComplexReductive E G) :
    ∃ c : ExpChart G E,
      (∀ X g, ExpGraph E G X g ↔ c.exp X = g) ∧
      (∀ X, chartD E E c.exp 0 X = X) ∧
      MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨q,hs,hz,dq,di,add,d,graph⟩ := canonicalCartanExponential hG
  have ar (X : E) (s t : ℝ) : q ((s+t) • X) = q (s • X) * q (t • X) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (s+t), RCLike.real_smul_eq_coe_smul (K := ℂ) s,
       RCLike.real_smul_eq_coe_smul (K := ℂ) t, RCLike.ofReal_add]
    exact add X (s : ℂ) (t : ℂ)
  have prod (g : G) : ∀ᶠ p in 𝓝 (0 : E × E),
      DifferentiableAt ℂ (chartProduct q g) p := by
    let k := fun p : E × E => g * q p.1 * g⁻¹ * q p.2
    have mk {a b : E × E → G} {p : E × E}
        (da : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) a p)
        (db : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) b p) :
        MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun x => a x * b x) p :=
      (hG.1 (a p,b p)).comp p (da.prodMk db)
    have dk : MDifferentiable 𝓘(ℂ,E × E) 𝓘(ℂ,E) k := by
      intro p
      have df : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun x : E × E => x.1) p :=
        mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
      have ds : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun x : E × E => x.2) p :=
        mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
      exact mk (mk (mk mdifferentiableAt_const ((dq p.1).comp p df))
        mdifferentiableAt_const) ((dq p.2).comp p ds)
    have tk : Tendsto k (𝓝 0) (𝓝 1) := by
      have e : k 0 = 1 := by simp [k,hz]
      simpa only [e] using (dk 0).continuousAt.tendsto
    filter_upwards [tk.eventually di] with p hp
    exact mdifferentiableAt_iff_differentiableAt.mp (hp.comp p (dk p))
  have reg (g : G) : ∀ᶠ p in 𝓝 (0 : E × E),
      DifferentiableAt ℂ (chartProduct q g) p ∧
      DifferentiableAt ℂ (fderiv ℂ (chartProduct q g)) p := by
    filter_upwards [(prod g).eventually_nhds] with p hp
    exact ⟨hp.self_of_nhds,differentiableAt_jacobian hp⟩
  exact ⟨⟨q,hs,hz,ar,reg⟩,graph,d,dq⟩

private lemma cartanValue (hG : IsComplexReductive E G) (c : ExpChart G E)
    (graph : ∀ X g, ExpGraph E G X g ↔ c.exp X = g)
    (X : E) (d : ℂ →+ Additive G) (hd : Generates E G X d) (t : ℝ) :
    c.exp (t • X) = evalLine d (t : ℂ) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t]
  apply (graph _ _).mp
  obtain ⟨u,hu,eq⟩ := cartanLineScale hd (t : ℂ)
  exact ⟨u,hu,by rw [eq,one_mul]⟩

variable [IsTopologicalGroup G]

theorem cartanCompactLieCoe (hG : IsComplexReductive E G)
    (c : ExpChart G E) (graph : ∀ X g, ExpGraph E G X g ↔ c.exp X = g)
    (L : Subgroup G) (hL : IsCompact (L : Set G)) :
    (compactLie c L hL : Set E) = subgroupLie E G L := by
  ext X
  constructor
  · intro h
    obtain ⟨d,hd,_⟩ := (graph X (c.exp X)).mpr rfl
    refine ⟨d,hd,fun t => ?_⟩
    rw [← cartanValue hG c graph X d hd t]
    exact h t
  · rintro ⟨d,hd,h⟩ t
    rw [cartanValue hG c graph X d hd t]
    exact h t

theorem cartanCompactLieDisjoint (hG : IsComplexReductive E G)
    (c : ExpChart G E) (graph : ∀ X g, ExpGraph E G X g ↔ c.exp X = g)
    (L : Subgroup G) (hL : IsMaximalCompact L) :
    Disjoint (compactLie c L hL.1) (imaginary (compactLie c L hL.1)) := by
  have eq := cartanCompactLieCoe hG c graph L hL.1
  refine Submodule.disjoint_def.mpr ?_
  rintro _ hx ⟨y,hy,rfl⟩
  have h₁ : y ∈ subgroupLie E G L := eq ▸ (show y ∈ (compactLie c L hL.1 : Set E) from hy)
  have h₂ : Complex.I • y ∈ subgroupLie E G L := by
    rw [← eq]
    exact hx
  rw [cartanTangentDisjoint hG L hL y h₁ h₂,map_zero]

theorem cartanProductImmersion (hG : IsComplexReductive E G)
    (c : ExpChart G E) (graph : ∀ X g, ExpGraph E G X g ↔ c.exp X = g)
    (L : Subgroup G) (hL : IsMaximalCompact L)
    (X : compactLie c L hL.1) (a : L) :
    Function.Injective (differential c L hL.1 X a) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hm : ∀ K : Subgroup G, L ≤ K → IsCompact (K : Set G) → K = L :=
    fun K h₁ h₂ => le_antisymm (hL.2 K h₂ h₁) h₁
  obtain ⟨r,v⟩ := transportedRange c L hL.1 hm
  have inj : Function.Injective (differential c L hL.1 0 1) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨Y,B⟩ e
    rw [v] at e
    have h : Complex.I • (Y : E) = -(B : E) := eq_neg_of_add_eq_zero_left e
    have e0 : Complex.I • (Y : E) = 0 := by
      apply Submodule.disjoint_def.mp (cartanCompactLieDisjoint hG c graph L hL)
      · rw [h]
        exact (compactLie c L hL.1).neg_mem B.property
      · exact ⟨Y.val,Y.property,rfl⟩
    have y : (Y : E) = 0 := (smul_eq_zero.mp e0).resolve_left Complex.I_ne_zero
    have b : (B : E) = 0 := by simpa only [e0,zero_add] using e
    exact Prod.ext (Subtype.ext y) (Subtype.ext b)
  have rank := LinearMap.finrank_range_of_inj inj
  rw [(r 0 1).2.1] at rank
  have eq := LinearMap.finrank_range_add_finrank_ker (differential c L hL.1 X a)
  rw [(r X a).2.1,rank] at eq
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (eq.trans (Nat.add_zero _).symm)))

/-- The compact tangent space and its imaginary translate are disjoint.
The product differential identifies their direct sum with the image at
every point, and every induced map on right cosets is injective.
The remaining surjectivity question is independent of K. -/
theorem cartanImmersionAndCosets (hG : IsComplexReductive E G)
    (L : Subgroup G) (hL : IsMaximalCompact L) :
    (∀ K : Subgroup L,
      (∀ (X : ↥(subgroupLie E G L)) (a : L) (x : G),
        ExpGraph E G (Complex.I • (X : E)) x →
        cartanCosetMap L K (X, QuotientGroup.mk a) =
          QuotientGroup.mk (x * (a : G))) ∧
      Function.Injective (cartanCosetMap (E := E) L K) ∧
      (Function.Surjective (cartanCosetMap (E := E) L K) ↔
        ∀ g : G, ∃ (X : ↥(subgroupLie E G L)) (x : G) (a : L),
          ExpGraph E G (Complex.I • (X : E)) x ∧ x * (a : G) = g)) ∧
    ∃ c : ExpChart G E, (∀ X g, ExpGraph E G X g ↔ c.exp X = g) ∧
      (∀ X, chartD E E c.exp 0 X = X) ∧ MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp ∧
      (compactLie c L hL.1 : Set E) = subgroupLie E G L ∧
      Disjoint (compactLie c L hL.1) (imaginary (compactLie c L hL.1)) ∧
      (∀ Y B : compactLie c L hL.1,
        differential c L hL.1 0 1 (Y,B) = Complex.I • (Y : E) + (B : E)) ∧
      (∀ (X : compactLie c L hL.1) (a : L),
        DifferentiableAt ℝ (transported c L hL.1 X a) 0 ∧
        Function.Injective (differential c L hL.1 X a) ∧
        LinearMap.range (differential c L hL.1 X a) =
          compactLie c L hL.1 ⊔ imaginary (compactLie c L hL.1)) := by
  obtain ⟨c,graph,d,hol⟩ := cartanExpChart hG
  have hm : ∀ K : Subgroup G, L ≤ K → IsCompact (K : Set G) → K = L :=
    fun K h₁ h₂ => le_antisymm (hL.2 K h₂ h₁) h₁
  obtain ⟨r,v⟩ := transportedRange c L hL.1 hm
  exact ⟨cartanCosetMapProperties hG L hL,c,graph,d,hol,
    cartanCompactLieCoe hG c graph L hL.1,cartanCompactLieDisjoint hG c graph L hL,
    v,fun X a => ⟨(r X a).1,cartanProductImmersion hG c graph L hL X a,(r X a).2.1⟩⟩

end ComplexFiberBundle.Algebra.LieGroups
end
