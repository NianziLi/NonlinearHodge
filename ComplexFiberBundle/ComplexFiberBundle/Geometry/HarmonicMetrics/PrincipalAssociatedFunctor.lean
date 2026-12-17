import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedHiggsGluing

/-! # The faithful functor on objects assembled from principal charts -/
noncomputable section
open Filter CategoryTheory Set
open scoped Manifold Topology
namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations
universe u

section Cosets
variable {G H B : Type*} [Group G] [Group H] {K : Subgroup G} {M : Subgroup H}

/-- Extension of a reduction along a group homomorphism. Normality of the
isotropy subgroups is unnecessary. -/
def extensionOnCosets (p : G →* H) (hp : K ≤ M.comap p) : G ⧸ K → H ⧸ M :=
  Quotient.map' p (fun _ _ h => QuotientGroup.leftRel_apply.mpr
    (by simpa using hp (QuotientGroup.leftRel_apply.mp h)))

theorem extensionOnCosets_equivariant (p : G →* H) (hp : K ≤ M.comap p) (g : G) (t : G ⧸ K) :
    extensionOnCosets p hp (g • t) = p g • extensionOnCosets p hp t := by
  induction t using Quotient.inductionOn with
  | _ a => exact congrArg (fun h : H => (QuotientGroup.mk h : H ⧸ M)) (p.map_mul g a)

/-- One local lift of the common homogeneous-space map projects to a lift
of each induced reduction. -/
theorem extended_frame (p : G →* H) (hp : K ≤ M.comap p)
    (h : B → G ⧸ K) (g : B → G) (hg : ∀ x, QuotientGroup.mk (g x) = h x) (x : B) :
    QuotientGroup.mk (p (g x)) = extensionOnCosets p hp (h x) := by
  rw [← hg x]
  rfl

/-- If the image of the common compact subgroup is contained in the
endpoint compact subgroup after conjugation, the induced map is
[h] ↦ [p(h)c⁻¹]. -/
def adjustedExtensionOnCosets (p : G →* H) (c : H)
    (hc : ∀ g ∈ K, c * p g * c⁻¹ ∈ M) : G ⧸ K → H ⧸ M :=
  Quotient.map' (fun g => p g * c⁻¹) (by
    intro a b h
    apply QuotientGroup.leftRel_apply.mpr
    have e := hc (a⁻¹ * b) (QuotientGroup.leftRel_apply.mp h)
    simpa only [mul_inv_rev, inv_inv, mul_assoc, map_mul, map_inv] using e)

@[simp] theorem adjustedExtensionOnCosets_mk (p : G →* H) (c : H)
    (hc : ∀ g ∈ K, c * p g * c⁻¹ ∈ M) (g : G) :
    adjustedExtensionOnCosets p c hc (QuotientGroup.mk g) =
      QuotientGroup.mk (p g * c⁻¹) := rfl

theorem adjustedExtensionOnCosets_equivariant (p : G →* H) (c : H)
    (hc : ∀ g ∈ K, c * p g * c⁻¹ ∈ M) (a : G) (v : G ⧸ K) :
    adjustedExtensionOnCosets p c hc (a • v) = p a • adjustedExtensionOnCosets p c hc v := by
  induction v using Quotient.inductionOn with
  | _ v =>
    change QuotientGroup.mk (p (a * v) * c⁻¹) = (QuotientGroup.mk (p a * (p v * c⁻¹)) : H ⧸ M)
    rw [map_mul,mul_assoc]

/-- The lifted endpoint gauge has the adjusted frame on each fiber. -/
theorem adjustedExtensionOnCosets_frame (p : G →* H) (c : H)
    (hc : ∀ g ∈ K, c * p g * c⁻¹ ∈ M)
    (h : B → G ⧸ K) (g : B → G) (hg : ∀ x, QuotientGroup.mk (g x) = h x) (x : B) :
    QuotientGroup.mk (p (g x) * c⁻¹) = adjustedExtensionOnCosets p c hc (h x) := by
  rw [← hg x,adjustedExtensionOnCosets_mk]


/-- Applying the adjusted quotient map to a common equivariant
reduction induces an equivariant reduction for the endpoint
monodromy. -/
theorem adjustedExtensionOnCosets_reduction
    {Δ T : Type*} [Group Δ] [MulAction Δ T]
    (p : G →* H) (c : H) (hc : ∀ g ∈ K, c * p g * c⁻¹ ∈ M)
    (σ : Δ →* G) (ρ : Δ →* H) (agree : p.comp σ = ρ)
    (h : T → G ⧸ K) (equiv : ∀ δ t, h (δ • t) = σ δ • h t)
    (δ : Δ) (t : T) :
    adjustedExtensionOnCosets p c hc (h (δ • t)) =
      ρ δ • adjustedExtensionOnCosets p c hc (h t) := by
  rw [equiv,adjustedExtensionOnCosets_equivariant]
  exact congrArg (fun k : H => k • adjustedExtensionOnCosets p c hc (h t))
    (DFunLike.congr_fun agree δ)

end Cosets

variable {Γ E : Type u} [Group Γ] [MulAction Γ E] (R : Groups Γ)
variable {S : ComplexManifold.{u}}
local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)
variable {T : Object R → ComplexManifold.{u}} {V : Object R → Type u}
  [∀ A, NormedAddCommGroup (V A)] [∀ A, NormedSpace ℂ (V A)] [∀ A, Bracket (V A) (V A)]
variable (P : ∀ A, AssociatedHiggs.Atlas S (T A) (V A))
  (ident : ∀ A, Suspended R E A ≃ (T A).carrier)
local notation "Ob" => fun A => AssociatedHiggs.object (P A)

/-- For one endpoint, the induced orbit is written in the actual suspension
chart. The comparison of principal fields concerns Lie-algebra coordinates;
no equality of associated Higgs fields is part of these inputs. -/
structure OrbitCoordinates {i : R.Index} (A : Object R) (p : R.G i →* R.G A.i)
    {U W : ComplexManifold.{u}} (lift : U.carrier → E) (g : U.carrier → R.G i)
    (s : U.carrier) (y : A.fiber.carrier) (o : W.carrier) (κ : W.carrier → R.G i)
    (α : S.model → W.model) where
  frame : (P A).Index
  member : chartFromGauge R Ob ident A p lift g (s,y) ∈ (P A).patch frame
  localGroup : V A → R.G A.i
  coordinate : W.carrier → V A
  zero : coordinate o = 0
  hol : MDifferentiableAt J(W) 𝓘(ℂ,V A) coordinate o
  parameter : ∀ᶠ t in 𝓝 o, localGroup (coordinate t) = p (κ t)
  orbit : (P A).orbit frame (chartFromGauge R Ob ident A p lift g (s,y)) =ᶠ[𝓝 (0 : V A)]
    fun v => chartFromGauge R Ob ident A p lift g (s, localGroup v • y)
  principal (b) : (P A).principal frame ((P A).projection (chartFromGauge R Ob ident A p lift g (s,y))) b =
    mfderiv J(W) 𝓘(ℂ,V A) coordinate o (α b)

variable {R P ident}
theorem OrbitCoordinates.field {i : R.Index} {A : Object R} {p : R.G i →* R.G A.i}
    {U W : ComplexManifold.{u}} {lift : U.carrier → E} {g : U.carrier → R.G i}
    {s y o κ α} (c : OrbitCoordinates R P ident A p (U := U) (W := W) lift g s y o κ α) (b : S.model) :
    (AssociatedHiggs.object (P A)).theta (chartFromGauge R Ob ident A p lift g (s,y)) b =
    mfderiv J(W) J(T A) (fun t => chartFromGauge R Ob ident A p lift g (s, p (κ t) • y)) o (α b) := by
  let x := chartFromGauge R Ob ident A p lift g (s,y)
  have ho : MDifferentiableAt 𝓘(ℂ,V A) J(T A) ((P A).orbit c.frame x) (c.coordinate o) := by
    rw [c.zero]; exact (P A).orbitHol _ _ c.member
  have he : (P A).orbit c.frame x ∘ c.coordinate =ᶠ[𝓝 o]
      fun t => chartFromGauge R Ob ident A p lift g (s,p (κ t) • y) := by
    have ht : Tendsto c.coordinate (𝓝 o) (𝓝 0) := c.zero ▸ c.hol.continuousAt
    filter_upwards [c.parameter, c.orbit.comp_tendsto ht] with t ht horbit
    exact horbit.trans (congrArg (fun h : R.G A.i => chartFromGauge R Ob ident A p lift g (s,h • y)) ht)
  change AssociatedHiggs.theta (P A) x b = _
  rw [AssociatedHiggs.theta_in_frame (P A) c.frame c.member]
  change mfderiv 𝓘(ℂ,V A) J(T A) ((P A).orbit c.frame x) 0 ((P A).principal c.frame ((P A).projection x) b) = _
  rw [c.principal, ← c.zero]
  exact (mfderiv_comp_apply o ho c.hol (α b)).symm.trans
    (congrArg (fun f : W.model →L[ℂ] (T A).model => f (α b)) (he.mfderiv_eq (I := J(W)) (I' := J(T A))))

variable (R P ident)
/-- Local correspondence data on a single frame of a common principal
reduction. Endpoint coordinates are allowed to use distinct Lie algebras. -/
structure PrincipalComparison {A B : Object R} (f : A ⟶ B) (x : (T A).carrier) where
  i : R.Index
  p : R.G i →* R.G A.i
  q : R.G i →* R.G B.i
  permitted₁ : R.permitted p
  permitted₂ : R.permitted q
  equivariant (h y) : f.map (p h • y) = q h • f.map y
  patch : ComplexManifold.{u}
  s : patch.carrier
  y : A.fiber.carrier
  lift : patch.carrier → E
  gauge : patch.carrier → R.G i
  sourceValue : chartFromGauge R Ob ident A p lift gauge (s,y) = x
  sourceHol : MDifferentiableAt (J(patch).prod J(A.fiber)) J(T A) (chartFromGauge R Ob ident A p lift gauge) (s,y)
  targetHol : MDifferentiableAt (J(patch).prod J(B.fiber)) J(T B) (chartFromGauge R Ob ident B q lift gauge) (s,f.map y)
  inverseChart : (T A).carrier → patch.carrier × A.fiber.carrier
  inverseValue : inverseChart x = (s,y)
  inverseHol : MDifferentiableAt J(T A) (J(patch).prod J(A.fiber)) inverseChart x
  inverseRight : chartFromGauge R Ob ident A p lift gauge ∘ inverseChart =ᶠ[𝓝 x] id
  parameters : ComplexManifold.{u}
  origin : parameters.carrier
  κ : parameters.carrier → R.G i
  atIdentity : κ origin = 1
  orbitHol : MDifferentiableAt J(parameters) J(A.fiber) (fun z => p (κ z) • y) origin
  α : S.model → parameters.model
  left : OrbitCoordinates R P ident A p lift gauge s y origin κ α
  right : OrbitCoordinates R P ident B q lift gauge s (f.map y) origin κ α

variable {R P ident}
def PrincipalComparison.toCommon {A B : Object R} {f : A ⟶ B} {x}
    (c : PrincipalComparison R P ident f x) : CommonFrameAt R Ob ident f x where
  i := c.i
  p := c.p
  q := c.q
  permitted₁ := c.permitted₁
  permitted₂ := c.permitted₂
  equivariant := c.equivariant
  patch := c.patch
  point := c.s
  fiberPoint := c.y
  lift := c.lift
  gauge := c.gauge
  sourceValue := c.sourceValue
  sourceHol := c.sourceHol
  targetHol := c.targetHol
  inverseChart := c.inverseChart
  inverseValue := c.inverseValue
  inverseHol := c.inverseHol
  inverseRight := c.inverseRight
  parameters := c.parameters
  origin := c.origin
  groupChart := c.κ
  atIdentity := c.atIdentity
  orbitHol := c.orbitHol
  principalField := c.α
  sourceField b := (congrArg (fun z : (T A).carrier => AssociatedHiggs.theta (P A) z (b : S.model))
    c.sourceValue).symm.trans (c.left.field b)
  targetField := c.right.field

variable (R P ident)
variable (base : E → S.carrier)
  (proj_mk : ∀ (A : Object R) (e : E) (y : A.fiber.carrier),
    (P A).projection (ident A (Quotient.mk _ (e,y))) = base e)
  (principal : ∀ {A B : Object R} (f : A ⟶ B) x, Nonempty (PrincipalComparison R P ident f x))

include proj_mk in
theorem assembled_over {A B : Object R} (f : A ⟶ B) (x : (T A).carrier) :
    (P B).projection (higgsUnderlying R Ob ident f x) = (P A).projection x := by
  obtain ⟨q,rfl⟩ := (ident A).surjective x
  induction q using Quotient.inductionOn with
  | _ z =>
    have he := congrArg (fun t : Suspended R E A => (P B).projection (ident B (suspendedMap R f t)))
      ((ident A).symm_apply_apply (Quotient.mk _ z))
    exact he.trans ((proj_mk B z.1 (f.map z.2)).trans (proj_mk A z.1 z.2).symm)

def assembledFunctor : Object R ⥤ HiggsMorphisms.Object S :=
  simpsonFromPrincipalFrames R Ob ident (assembled_over R P ident base proj_mk)
    (fun f x => ⟨(principal f x).some.toCommon⟩)

theorem assembledFunctor_faithful (e : E) (free : ∀ γ : Γ, γ • e = e → γ = 1) :
    (assembledFunctor R P ident base proj_mk @principal).Faithful :=
  simpsonFromPrincipalFrames_faithful _ _ _ _ _ e free

end NonlinearHodge.PaperGeometry.AdmissiblePresentations
