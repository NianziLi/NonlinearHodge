import ComplexFiberBundle.Geometry.AssociatedBundles.InfinitesimalActionKernel

noncomputable section
open Filter NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections (Conj toConj)
open NzLean.ComplexGeometry
open NzLean.ComplexGeometry.C219 (unbarVector)
open NzLean.Arithmetic.AssociatedTau
open NzLean.DifferentialGeometry.AssociatedActionOnOneForms
open NzLean.DifferentialGeometry.LiftEffectivePrincipalConnections (atlasOf EffectiveQuotient)
open scoped Manifold ContDiff Topology Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.DifferentialGeometry.AssociatedCharts231
universe u v w
attribute [local instance] realModel
attribute [local instance] modelTower
attribute [local instance] Submersion.underlyingRealManifold

/-! Recognition of the quotient in an arbitrary smooth presentation. -/

section QuotientPresentation

variable {G H Y : ComplexManifold.{u}} [Group G.carrier] [Group H.carrier]
  [MulAction G.carrier Y.carrier]

theorem sameGroupFibers (q : EffectiveQuotient G H Y) (g k : G.carrier) :
    q.hom g = q.hom k ↔ effectiveGroupMap G Y g = effectiveGroupMap G Y k := by
  have aux {T : Type u} [Group T] (p : G.carrier →* T) :
      p g = p k ↔ p (k⁻¹ * g) = 1 := by
    rw [map_mul,map_inv]
    constructor
    · intro he
      rw [he,inv_mul_cancel]
    · intro he
      calc
        p g = p k * ((p k)⁻¹ * p g) := by rw [← mul_assoc,mul_inv_cancel,one_mul]
        _ = p k := by rw [he,mul_one]
  rw [aux q.hom,aux (effectiveGroupMap G Y),q.kernel,(groupQuotient G Y).2]

def imagePoint (q : EffectiveQuotient G H Y) (x : H.carrier) :
    (representation G Y).range := effectiveGroupMap G Y (Classical.choose (q.onto x))

theorem imagePoint_hom (q : EffectiveQuotient G H Y) (g : G.carrier) :
    imagePoint q (q.hom g) = effectiveGroupMap G Y g :=
  (sameGroupFibers q _ _).mp (Classical.choose_spec (q.onto (q.hom g)))

/-- The local lifting test for smooth maps to the image group. -/
def ImageSmooth (G Y T : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (a : T.carrier → (representation G Y).range)
    (x : T.carrier) : Prop :=
  ∃ b : T.carrier → G.carrier,ContMDiffAt 𝓘(ℝ,T.model) 𝓘(ℝ,G.model) ∞ b x ∧
    ∀ᶠ t in 𝓝 x,effectiveGroupMap G Y (b t) = a t

theorem smoothPresentation (q : EffectiveQuotient G H Y) :
    Function.Bijective (imagePoint q) ∧
    (∀ x y,imagePoint q (x * y) = imagePoint q x * imagePoint q y) ∧
    ∀ (T : ComplexManifold.{u}) (a : T.carrier → H.carrier) (x : T.carrier),
      ContMDiffAt 𝓘(ℝ,T.model) 𝓘(ℝ,H.model) ∞ a x ↔
        ImageSmooth G Y T (imagePoint q ∘ a) x := by
  have hi : Function.Injective (imagePoint q) := by
    intro x y he
    obtain ⟨g,rfl⟩ := q.onto x
    obtain ⟨k,rfl⟩ := q.onto y
    rw [imagePoint_hom,imagePoint_hom] at he
    exact (sameGroupFibers q g k).mpr he
  refine ⟨⟨hi,?_⟩,?_,?_⟩
  · intro p
    obtain ⟨g,rfl⟩ := (groupQuotient G Y).1 p
    exact ⟨q.hom g,imagePoint_hom q g⟩
  · intro x y
    obtain ⟨g,rfl⟩ := q.onto x
    obtain ⟨k,rfl⟩ := q.onto y
    rw [← map_mul,imagePoint_hom,imagePoint_hom,imagePoint_hom,map_mul]
  · intro T a x
    constructor
    · intro ha
      obtain ⟨g,hg⟩ := q.onto (a x)
      have hs := q.sectionAt g
      rw [hg] at hs
      obtain ⟨s,_,ds,es⟩ := hs
      refine ⟨s ∘ a,ds.comp x ha,?_⟩
      filter_upwards [ha.continuousAt.eventually es] with t ht
      change effectiveGroupMap G Y (s (a t)) = imagePoint q (a t)
      rw [← imagePoint_hom q,ht]
    · rintro ⟨b,db,eb⟩
      apply ((q.smooth (b x)).comp x db).congr_of_eventuallyEq
      filter_upwards [eb] with t ht
      apply hi
      change imagePoint q (a t) = imagePoint q (q.hom (b t))
      rw [imagePoint_hom]
      exact ht.symm

def groupChartMap {A B : ComplexManifold.{u}} [Group A.carrier] [Group B.carrier]
    (f : A.carrier → B.carrier) (z : A.model) : B.model :=
  unitChart B (f ((unitChart A).symm z))

theorem groupChartMap_center {A B : ComplexManifold.{u}} [Group A.carrier] [Group B.carrier]
    (f : A.carrier → B.carrier) (h : f 1 = 1) :
    groupChartMap (A := A) (B := B) f (unitCoord A) = unitCoord B := by
  change unitChart B (f ((unitChart A).symm (unitChart A 1))) = unitChart B 1
  rw [(unitChart A).left_inv (mem_chart_source _ _),h]

theorem groupChartSmooth {A B : ComplexManifold.{u}} [Group A.carrier] [Group B.carrier]
    (f : A.carrier → B.carrier) (h1 : f 1 = 1)
    (h : ContMDiffAt 𝓘(ℝ,A.model) 𝓘(ℝ,B.model) ∞ f 1) :
    (∀ᶠ z in 𝓝 (unitCoord A),f ((unitChart A).symm z) ∈ (unitChart B).source) ∧
    ContDiffAt ℝ ∞ (groupChartMap (A := A) (B := B) f) (unitCoord A) := by
  let e := unitChart A
  have ha : (1 : A.carrier) ∈ e.source := mem_chart_source _ _
  constructor
  · have hb : f 1 ∈ (unitChart B).source := by
      rw [h1]
      exact mem_chart_source _ _
    have hm : ∀ᶠ x in 𝓝 (e.symm (e 1)),f x ∈ (unitChart B).source := by
      rw [e.left_inv ha]
      exact h.continuousAt.eventually ((unitChart B).open_source.mem_nhds hb)
    exact (e.symm.continuousAt (e.map_source ha)).eventually hm
  · have hd := (contMDiffAt_iff.mp h).2
    change ContDiffWithinAt ℝ ∞
      (fun z => chartAt B.model (f 1) (f (e.symm z)))
      (Set.range (@id A.model)) (e 1) at hd
    rw [h1,Set.range_id,contDiffWithinAt_univ] at hd
    exact hd

def dpi (q : EffectiveQuotient G H Y) : G.model →L[ℝ] H.model :=
  fderiv ℝ (groupChartMap (A := G) (B := H) q.hom) (unitCoord G)

/-- The differential of any smooth quotient presentation has exactly
the fibers of the Lie algebra quotient of Lemma 2.28. -/
theorem quotientDifferential (hg : ComplexGroup G) (h : HolAction G Y)
    (q : EffectiveQuotient G H Y) :
    Function.Surjective (dpi q) ∧
    ∀ ξ η,dpi q ξ = dpi q η ↔ quotientMap h ξ = quotientMap h η := by
  let e := unitChart G
  let d := unitChart H
  let o := unitCoord G
  let t := unitCoord H
  let Q := groupChartMap (A := G) (B := H) q.hom
  have he : (1 : G.carrier) ∈ e.source := mem_chart_source _ _
  have hd : (1 : H.carrier) ∈ d.source := mem_chart_source _ _
  have hs := q.sectionAt 1
  rw [map_one] at hs
  obtain ⟨s,s0,ds,es⟩ := hs
  let R := groupChartMap (A := H) (B := G) s
  have hQ := groupChartSmooth (A := G) (B := H) q.hom (map_one _) (q.smooth 1)
  have hR := groupChartSmooth (A := H) (B := G) s s0 ds
  have q0 : Q o = t := groupChartMap_center (A := G) (B := H) q.hom (map_one _)
  have r0 : R t = o := groupChartMap_center (A := H) (B := G) s s0
  have dq : HasFDerivAt Q (dpi q) o := (hQ.2.differentiableAt (by simp)).hasFDerivAt
  have dr : HasFDerivAt R (fderiv ℝ R t) t := (hR.2.differentiableAt (by simp)).hasFDerivAt
  have es' : ∀ᶠ z in 𝓝 t,q.hom (s (d.symm z)) = d.symm z := by
    have ev : ∀ᶠ k in 𝓝 (d.symm (d 1)),q.hom (s k) = k := by
      rw [d.left_inv hd]
      exact es
    exact (d.symm.continuousAt (d.map_source hd)).eventually ev
  have qr : Q ∘ R =ᶠ[𝓝 t] id := by
    filter_upwards [hR.1,es',d.open_target.mem_nhds (d.map_source hd)] with z hz hu hv
    change d (q.hom (e.symm (e (s (d.symm z))))) = z
    rw [e.left_inv hz,hu,d.right_inv hv]
  have dq' : HasFDerivAt Q (dpi q) (R t) := by
    rw [r0]
    exact dq
  have eqD : (dpi q).comp (fderiv ℝ R t) = ContinuousLinearMap.id ℝ H.model := by
    rw [← (dq'.comp t dr).fderiv,qr.fderiv_eq,fderiv_id]
  have hk (ξ : G.model) : dpi q ξ = 0 ↔ quotientMap h ξ = 0 := by
    constructor
    · intro hξ
      apply (tangentKernel h ξ).mpr
      intro y
      let W := actionAtOne G Y y
      have dw : HasFDerivAt W ((fderiv ℂ W o).restrictScalars ℝ) o :=
        ((orbitSmooth h y).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
      have dwr : HasFDerivAt W ((fderiv ℂ W o).restrictScalars ℝ) (R (Q o)) := by
        rw [q0,r0]
        exact dw
      have drq : HasFDerivAt R (fderiv ℝ R t) (Q o) := by
        rw [q0]
        exact dr
      have em : ∀ᶠ z in 𝓝 (Q o),s (d.symm z) ∈ e.source ∧ q.hom (s (d.symm z)) = d.symm z := by
        rw [q0]
        exact hR.1.and es'
      have ew : W =ᶠ[𝓝 o] W ∘ R ∘ Q := by
        filter_upwards [hQ.1,dq.continuousAt.eventually em] with z hz hz'
        have hq : q.hom (s (d.symm (Q z))) = q.hom (e.symm z) :=
          hz'.2.trans (d.left_inv hz)
        have ha := (sameGroupFibers q _ _).mp hq
        change chartAt Y.model y (e.symm z • y) =
          chartAt Y.model y (e.symm (e (s (d.symm (Q z)))) • y)
        rw [e.left_inv hz'.1]
        exact congrArg (fun p : (representation G Y).range => chartAt Y.model y (p.val y)) ha.symm
      have hu := dw.unique ((dwr.comp o (drq.comp o dq)).congr_of_eventuallyEq ew)
      have hv : fderiv ℂ W o ξ = fderiv ℂ W o (fderiv ℝ R t (dpi q ξ)) :=
        DFunLike.congr_fun hu ξ
      rw [hξ,map_zero,map_zero] at hv
      exact hv
    · intro hξ
      obtain ⟨a,ha,da,ea⟩ := (kernelVelocity_iff hg h ξ).mp hξ
      have dq0 : HasFDerivAt Q (dpi q) (a 0) := by
        rw [ha]
        exact dq
      have eq : Q ∘ a =ᶠ[𝓝 (0 : ℝ)] fun _ => t := by
        filter_upwards [ea] with z hz
        change d (q.hom (e.symm (a z))) = d 1
        rw [(q.kernel _).mpr (((groupQuotient G Y).2 _).mp hz)]
      have dc : HasDerivAt (fun _ : ℝ => t) 0 0 := hasDerivAt_const _ _
      exact (dq0.comp_hasDerivAt 0 da).unique (dc.congr_of_eventuallyEq eq)
  refine ⟨fun v => ⟨fderiv ℝ R t v,DFunLike.congr_fun eqD v⟩,?_⟩
  intro ξ η
  calc
    dpi q ξ = dpi q η ↔ dpi q (ξ - η) = 0 := by rw [map_sub,sub_eq_zero]
    _ ↔ quotientMap h (ξ - η) = 0 := hk _
    _ ↔ quotientMap h ξ = quotientMap h η := by rw [map_sub,sub_eq_zero]

/-- Differentiate a group-valued function through the quotient in
coordinates centered at the identities of the two groups. -/
theorem throughDerivative (q : EffectiveQuotient G H Y)
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (φ : U → G.carrier) (x : U) (L : U →L[ℝ] G.model)
    (h0 : φ x = 1) (hm : ∀ᶠ z in 𝓝 x,φ z ∈ (unitChart G).source)
    (hd : HasFDerivAt (fun z => unitChart G (φ z)) L x) :
    fderiv ℝ (fun z => unitChart H (q.hom (φ z))) x = (dpi q).comp L := by
  let Q := groupChartMap (A := G) (B := H) q.hom
  have hq := groupChartSmooth (A := G) (B := H) q.hom (map_one _) (q.smooth 1)
  have dq : HasFDerivAt Q (dpi q) (unitChart G (φ x)) := by
    rw [h0]
    exact (hq.2.differentiableAt (by simp)).hasFDerivAt
  have eq : (fun z => unitChart H (q.hom (φ z))) =ᶠ[𝓝 x]
      Q ∘ (fun z => unitChart G (φ z)) := by
    filter_upwards [hm] with z hz
    change unitChart H (q.hom (φ z)) =
      unitChart H (q.hom ((unitChart G).symm (unitChart G (φ z))))
    rw [(unitChart G).left_inv hz]
  exact ((dq.comp x hd).congr_of_eventuallyEq eq).fderiv

/-- Differential of conjugation in H evaluated on a lifted vector. -/
def quotientAd (q : EffectiveQuotient G H Y) (g : G.carrier) : G.model →L[ℝ] H.model :=
  fderiv ℝ (fun z => unitChart H (q.hom g * q.hom ((unitChart G).symm z) * (q.hom g)⁻¹))
    (unitCoord G)

theorem quotientAd_eq (hg : ComplexGroup G) (q : EffectiveQuotient G H Y)
    (g : G.carrier) (ξ : G.model) : quotientAd q g ξ = dpi q (adjoint G g ξ) := by
  let e := unitChart G
  let o := unitCoord G
  let d := chartAt G.model g
  let A : G.model → G.model := fun w => d (g * e.symm w)
  let B : G.model → G.model := fun z => e (d.symm z * g⁻¹)
  let φ : G.model → G.carrier := fun w => g * e.symm w * g⁻¹
  have h1 : (1 : G.carrier) ∈ e.source := mem_chart_source _ _
  have hA := freezeLeft hg.1 g 1 g (by rw [mul_one]; exact mem_chart_source _ _)
  have hB := freezeRight hg.1 g g⁻¹ 1 (by rw [mul_inv_cancel]; exact h1)
  have a0 : A o = d g := by
    change d (g * e.symm (e 1)) = d g
    rw [e.left_inv h1,mul_one]
  have h0 : φ o = 1 := by
    change g * e.symm (e 1) * g⁻¹ = 1
    rw [e.left_inv h1,mul_one,mul_inv_cancel]
  have b0 : ContDiffAt ℂ ∞ B (A o) := by
    rw [a0]
    exact hB.2
  have bm : ∀ᶠ z in 𝓝 (A o),d.symm z * g⁻¹ ∈ e.source := by
    rw [a0]
    exact hB.1
  have am : ContDiffAt ℂ ∞ A o := hA.2
  have hm : ∀ᶠ w in 𝓝 o,φ w ∈ e.source := by
    filter_upwards [hA.1,am.continuousAt.eventually bm] with w hw hw'
    change d.symm (d (g * e.symm w)) * g⁻¹ ∈ e.source at hw'
    rw [d.left_inv hw] at hw'
    exact hw'
  have hc : ContDiffAt ℂ ∞ (fun w => e (φ w)) o := by
    apply (b0.comp o am).congr_of_eventuallyEq
    filter_upwards [hA.1] with w hw
    change e (g * e.symm w * g⁻¹) = e (d.symm (d (g * e.symm w)) * g⁻¹)
    rw [d.left_inv hw]
  have ht := throughDerivative q φ o _ h0 hm
    ((hc.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)
  have hv := DFunLike.congr_fun ht ξ
  simp only [φ,map_mul,map_inv] at hv
  exact hv

end QuotientPresentation

/-! Principal charts and the associated bundle. -/

variable {S G : ComplexManifold.{u}} [Group G.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P] (D : SmoothPrincipal S G E P)

end NzLean.DifferentialGeometry.AssociatedCharts231
end
