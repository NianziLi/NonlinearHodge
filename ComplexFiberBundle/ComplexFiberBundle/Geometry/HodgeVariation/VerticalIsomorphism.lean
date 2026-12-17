import ComplexFiberBundle.Geometry.HodgeVariation.VelocityGerm

noncomputable section

open Filter
open scoped Topology Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
universe u

variable {S T : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {J : HiggsMorphisms.Object T} {x : D.total.carrier}

namespace VerticalChange

def CoveredBy (D : HiggsMorphisms.Object S) (J : HiggsMorphisms.Object T)
    (φ : ComplexManifold.HolomorphicMap S T) (H : ComplexManifold.HolomorphicMap D.total J.total) :=
  ∀ a, J.projection (H a) = φ (D.projection a)

variable {φ : ComplexManifold.HolomorphicMap S T}
    {H : ComplexManifold.HolomorphicMap D.total J.total}

theorem overDerivative (cover : CoveredBy D J φ H) (a : D.total.carrier)
    (v : D.total.model) :
    holDerivative J.projection (H a) (holDerivative H a v) =
      holDerivative φ (D.projection a) (holDerivative D.projection a v) := by
  have e : J.projection ∘ H = φ ∘ D.projection := funext cover
  let F (g : D.total.carrier → T.carrier) : D.total.model →L[ℂ] T.model :=
    mfderiv 𝓘(ℂ,D.total.model) 𝓘(ℂ,T.model) g a
  have eq := congrArg F e
  dsimp only [F] at eq
  erw [mfderiv_comp a (J.projection.holomorphic (H a)) (H.holomorphic a),
    mfderiv_comp a (φ.holomorphic (D.projection a)) (D.projection.holomorphic a)] at eq
  exact congrArg (fun f : D.total.model →L[ℂ] T.model => f v) eq

/-- Obtain the vertical derivative from the commutative square. -/
def verticalMap (cover : CoveredBy D J φ H) (a : D.total.carrier) :
    NativeVertical D a →ₗ[ℂ] NativeVertical J (H a) :=
  ((mfderiv 𝓘(ℂ,D.total.model) 𝓘(ℂ,J.total.model) H a).toLinearMap.comp
    (NativeVertical D a).subtype).codRestrict _ (by
      intro v
      change holDerivative J.projection (H a) (holDerivative H a v.val) = 0
      have hv : holDerivative D.projection a v.val = 0 := v.property
      erw [overDerivative cover,hv,map_zero])

/-- The precise fiberwise comparison condition from `FiberwiseHolomorphicComparison`. The inverse
is only required to be holomorphic on the single fiber through x. -/
def FiberInverse (_cover : CoveredBy D J φ H) (x : D.total.carrier) : Prop :=
  ∃ k : {a : D.total.carrier // D.projection a = D.projection x} ≃
      {b : J.total.carrier // J.projection b = φ (D.projection x)},
    (∀ a, (k a).val = H a.val) ∧
      HolomorphicInAmbientChartsAt J.total.model D.total.model (H x) x
        (fun t => (k.symm t).val)

theorem vertical_bijective (cover : CoveredBy D J φ H)
    (hi : FiberInverse cover x) : Function.Bijective (verticalMap cover x) := by
  obtain ⟨k,hk,g,hg,dg,hgk⟩ := hi
  let i := chartAt D.total.model x
  let j := chartAt J.total.model (H x)
  have hx : x ∈ i.source := mem_chart_source _ _
  have hy : H x ∈ j.source := mem_chart_source _ _
  let G := fderiv ℂ g (j (H x))
  have d : HasFDerivAt g G (j (H x)) := (Eventually.self_of_nhds dg).hasFDerivAt
  have left (v : NativeVertical D x) :
      G (holDerivative H x v.val) = v.val := by
    obtain ⟨p,hp,ep⟩ := fiber_velocity D.projection x (D.submersive x) v.val v.property
    have hq := hp.map H
    have d' : HasFDerivAt g G ((j ∘ H ∘ p) 0) := by
      rw [Function.comp_apply,hq.initial]
      exact d
    apply (d'.comp_hasDerivAt 0 hq.deriv).unique
    apply hp.deriv.congr_of_eventuallyEq
    filter_upwards [ep,hq.tendsto.eventually hgk] with t ht hk'
    let a : {a : D.total.carrier // D.projection a = D.projection x} := ⟨p t,ht⟩
    let b : {b : J.total.carrier // J.projection b = φ (D.projection x)} :=
      ⟨H (p t),(cover _).trans (congrArg φ ht)⟩
    have ek : k a = b := Subtype.ext (hk a)
    have ki : (k.symm b).val = p t := by rw [← ek,k.symm_apply_apply]
    exact (hk' b.property).1.trans (congrArg i ki)
  constructor
  · intro v w eq
    apply Subtype.ext
    exact (left v).symm.trans ((congrArg G (congrArg Subtype.val eq)).trans (left w))
  · intro w
    obtain ⟨p,hp,ep⟩ := fiber_velocity J.projection (H x) (J.submersive (H x)) w.val w.property
    let z := g ∘ j ∘ p
    have hz : z 0 = i x := by
      change g (j (p 0)) = _
      rw [hp.initial]
      exact hg
    have dz : HasDerivAt z (G w.val) 0 := by
      have d' : HasFDerivAt g G ((j ∘ p) 0) := by
        rw [Function.comp_apply,hp.initial]
        exact d
      exact d'.comp_hasDerivAt 0 hp.deriv
    have tz : Tendsto z (𝓝 0) (𝓝 (i x)) := hz ▸ dz.continuousAt.tendsto
    let q := i.symm ∘ z
    have hq : AtVelocity D.total x q (G w.val) := by
      refine ⟨?_,by change i.symm (z 0) = _; rw [hz,i.left_inv hx],?_⟩
      · simpa only [i.left_inv hx] using
          (i.symm.continuousAt (i.map_source hx)).tendsto.comp tz
      · exact dz.congr_of_eventuallyEq ((tz.eventually_mem
          (i.open_target.mem_nhds (i.map_source hx))).mono fun t ht => i.right_inv ht)
    have eq : ∀ᶠ t in 𝓝 (0 : ℂ), D.projection (q t) = D.projection x ∧ H (q t) = p t := by
      filter_upwards [ep,hp.tendsto.eventually hgk] with t ht hk'
      let b : {b : J.total.carrier // J.projection b = φ (D.projection x)} :=
        ⟨p t,ht.trans (cover x)⟩
      have eqb : q t = (k.symm b).val :=
        (congrArg i.symm (hk' b.property).1).trans (i.left_inv (hk' b.property).2)
      rw [eqb]
      refine ⟨(k.symm b).property,?_⟩
      exact (hk (k.symm b)).symm.trans (congrArg Subtype.val (k.apply_symm_apply b))
    refine ⟨⟨G w.val,hq.vertical D.projection (eq.mono fun t ht => ht.1)⟩,Subtype.ext ?_⟩
    exact (hq.map H).deriv.unique (hp.deriv.congr_of_eventuallyEq
      (eq.mono fun t ht => congrArg j ht.2))

/-- The vertical isomorphism is a consequence of the geometric
fiberwise comparison. No differential comparison is assumed. -/
def ofFiberInverse (cover : CoveredBy D J φ H)
    (hi : FiberInverse cover x) : VerticalChange D x J (H x) where
  base := (holDerivative φ (D.projection x)).toLinearMap
  total := (holDerivative H x).toLinearMap
  vert := LinearEquiv.ofBijective (verticalMap cover x) (vertical_bijective cover hi)
  vertical _ := rfl
  over := overDerivative cover x

end VerticalChange
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
end