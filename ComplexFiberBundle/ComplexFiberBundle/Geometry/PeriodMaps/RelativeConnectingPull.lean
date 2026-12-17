import ComplexFiberBundle.Geometry.PeriodMaps.RelativeConnectingImage

/-! Pullback of local primitives and of their connecting sections for
a commutative square. All comparisons are on arbitrary opens and the
maps on sections are defined after sheafification. -/

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X Y T : Type} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace T]
  {f : X → S} {h : Y → T} {e : Y → X} {g : T → S}
  {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

structure PullSquare (f : X → S) (h : Y → T) (e : Y → X) (g : T → S) : Prop where
  hf : Continuous f
  hh : Continuous h
  he : Continuous e
  hg : Continuous g
  comm : ∀ y, f (e y) = g (h y)

def PullsCoeff (K : Cech.Coeff X A) (K' : Cech.Coeff Y B) (e : Y → X)
    (k : A →+ B) : Prop := ∀ y u, u ∈ K (e y) → act e k u ∈ K' y

namespace PullSquare

variable (q : PullSquare f h e g)
  {K : Cech.Coeff X A} {K' : Cech.Coeff Y B} {k : A →+ B}
  (r : PullsCoeff K K' e k)
  {U V : Opens S}

theorem over {y : Y} (hy : y ∈ preOpen q.hh (along g q.hg V)) :
    e y ∈ preOpen q.hf V := by
  change f (e y) ∈ V
  rw [q.comm]
  exact hy

def pullCode (a : Code K (preOpen q.hf V)) :
    Code K' (preOpen q.hh (along g q.hg V)) where
  rep y := act e k (a.rep (e y))
  lift y hy := by
    obtain ⟨u,hu⟩ := a.lift _ (q.over hy)
    refine ⟨act e k u,?_⟩
    filter_upwards [(q.he.continuousAt (x := y)).eventually hu] with z hz
    rw [← map_sub]
    exact r z _ hz

def pullOne (V : Opens S) : HOne K (preOpen q.hf V) →
    HOne K' (preOpen q.hh (along g q.hg V)) := by
  refine Quot.lift (fun a => clQ (q.pullCode r a)) ?_
  rintro a b ⟨u,hu⟩
  apply Quot.sound
  refine ⟨act e k u,fun y hy => ?_⟩
  have hy' := r y _ (hu _ (q.over hy))
  rw [map_sub,map_sub] at hy'
  exact hy'

def pullGerm (t : T) : ContinuousGerm q.hf K (g t) → ContinuousGerm q.hh K' t := by
  refine Quot.lift (fun a : NeighborhoodClass q.hf K (g t) =>
    openGerm q.hh _ (along g q.hg a.dom) (q.pullOne r a.dom a.cls) a.mem) ?_
  rintro ⟨U,hu,a⟩ ⟨V,hv,d⟩ ⟨i,hi⟩
  change V ≤ U at i
  change resH (pre_le q.hf i) a = d at hi
  subst d
  refine Quot.inductionOn a ?_
  intro c
  apply Quot.sound
  exact ⟨fun _ h => i h,rfl⟩

def pullSections (V : Opens S) (u : continuousSections q.hf K V) :
    continuousSections q.hh K' (along g q.hg V) := by
  refine ⟨fun y => q.pullGerm r y.val (u.val ⟨g y.val,y.property⟩),?_⟩
  intro y
  obtain ⟨W,hw,a,ha⟩ := u.property ⟨g y.val,y.property⟩
  exact ⟨along g q.hg W, hw, q.pullOne r W a,
    fun z hz => congrArg (q.pullGerm r z.val) (ha ⟨g z.val,z.property⟩ hz)⟩

theorem pullSections_eta (V : Opens S) (a : HOne K (preOpen q.hf V)) :
    q.pullSections r V (continuousEta q.hf K V a) =
      continuousEta q.hh K' (along g q.hg V) (q.pullOne r V a) := rfl

theorem pullSections_res (i : U ≤ V) (u : continuousSections q.hf K V) :
    continuousRes q.hh (show along g q.hg U ≤ along g q.hg V from fun _ hy => i hy)
      (q.pullSections r V u) =
      q.pullSections r U (continuousRes q.hf i u) := rfl

open LocalPrimitives

section Forms
variable {L : Cech.Coeff X A} {L' : Cech.Coeff Y B} (s : PullsCoeff L L' e k)

def pullPrimitive (a : LocalPrimitives K L (preOpen q.hf V)) :
    LocalPrimitives K' L' (preOpen q.hh (along g q.hg V)) :=
  ⟨q.pullCode r a.code,fun y hy => s y _ (a.reg _ (q.over hy))⟩

def pullForms (V : Opens S) : Forms K L (preOpen q.hf V) →
    Forms K' L' (preOpen q.hh (along g q.hg V)) := by
  refine Quotient.lift (fun a => form (q.pullPrimitive r s a)) ?_
  intro a b hab
  apply Quotient.sound
  change Same _ _
  intro y hy
  have he := r y _ (hab _ (q.over hy))
  rw [map_sub] at he
  exact he

theorem pullForms_res (i : U ≤ V) (a : Forms K L (preOpen q.hf V)) :
    LocalPrimitives.restrict
      (pre_le q.hh (show along g q.hg U ≤ along g q.hg V from fun _ hy => i hy))
        (q.pullForms r s V a) =
      q.pullForms r s U (LocalPrimitives.restrict (pre_le q.hf i) a) :=
  Quotient.inductionOn a (fun _ => rfl)

theorem delta_pull (V : Opens S) (a : Forms K L (preOpen q.hf V)) :
    q.pullOne r V (delta a) = delta (q.pullForms r s V a) :=
  Quotient.inductionOn a (fun _ => rfl)

theorem edge_pull (V : Opens S) (a : Forms K L (preOpen q.hf V)) :
    q.pullSections r V (edge q.hf V a) =
      edge q.hh (along g q.hg V) (q.pullForms r s V a) := by
  rw [edge,edge,pullSections_eta,delta_pull q r s]

end Forms

section Natural
variable {L : Cech.Coeff X C} {L' : Cech.Coeff Y D} {l : C →+ D}
  {i : A →+ C} {j : B →+ D} (s : PullsCoeff L L' e l)
  (m : MapsCoeff K L i) (m' : MapsCoeff K' L' j)
  (comm : ∀ x, l (i x) = j (k x))

include comm in
theorem mapCode_pull (a : Code K (preOpen q.hf V)) :
    q.pullCode s (m.mapCode a) = m'.mapCode (q.pullCode r a) := by
  have he : (q.pullCode s (m.mapCode a)).rep = (m'.mapCode (q.pullCode r a)).rep :=
    funext fun _ => funext fun _ => comm _
  generalize q.pullCode s (m.mapCode a) = u at he ⊢
  generalize m'.mapCode (q.pullCode r a) = v at he ⊢
  cases u
  cases v
  cases he
  rfl

include comm in
theorem mapOne_pull (a : HOne K (preOpen q.hf V)) :
    q.pullOne s V (m.mapHOne _ a) = m'.mapHOne _ (q.pullOne r V a) := by
  refine Quot.inductionOn a ?_
  intro c
  exact congrArg clQ (q.mapCode_pull r s m m' comm c)

include comm in
theorem mapGerm_pull (t : T) (a : ContinuousGerm q.hf K (g t)) :
    q.pullGerm s t (m.mapGerm q.hf _ a) = m'.mapGerm q.hh _ (q.pullGerm r t a) := by
  refine Quot.inductionOn a ?_
  rintro ⟨V,ht,c⟩
  exact congrArg (fun d => openGerm q.hh L' (along g q.hg V) d (show t ∈ along g q.hg V from ht))
    (q.mapOne_pull r s m m' comm c)

include comm in
theorem mapSections_pull (V : Opens S) (u : continuousSections q.hf K V) :
    q.pullSections s V (m.mapSections q.hf V u) =
      m'.mapSections q.hh _ (q.pullSections r V u) := by
  apply Subtype.ext
  funext t
  exact q.mapGerm_pull r s m m' comm t.val (u.val ⟨g t.val,t.property⟩)

end Natural

section Inverse
variable {P : ∀ t : S, Germ (𝓝 t) A → Prop} {M : S → Type} [∀ t, AddCommGroup (M t)]
  {Q : ∀ t : T, Germ (𝓝 t) B → Prop} {N : T → Type} [∀ t, AddCommGroup (N t)]
  (G : ∀ t, GermCoordinates t P (M t)) (J : ∀ t, GermCoordinates t Q (N t))
  (hk : PullsBaseGerms P Q g k)

include q hk in
theorem inv : PullsCoeff (invCoeff f P G) (invCoeff h Q J) e k :=
  act_reg G J q.he q.comm k hk

/-- This is precisely the pullback used by canonicalPullback for the
inverse-image sheaves, also for sections with no global code. -/
theorem pullSections_inv (V : Opens S) (u : continuousSections q.hf (invCoeff f P G) V) :
    q.pullSections (q.inv G J hk) V u =
      liftSections q.hf G J k q.hh q.he q.hg q.comm hk V u := by
  apply Subtype.ext
  funext t
  change q.pullGerm (q.inv G J hk) t.val (u.val ⟨g t.val,t.property⟩) =
    liftGerm q.hf G J k q.hh q.he q.hg q.comm hk t.val (u.val ⟨g t.val,t.property⟩)
  refine Quot.inductionOn (u.val ⟨g t.val,t.property⟩) ?_
  rintro ⟨W,ht,c⟩
  exact Quot.inductionOn c (fun _ => rfl)

end Inverse

section Analytic

variable (E F R Z : Type)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
  [NormedAddCommGroup R] [NormedSpace ℂ R] [ChartedSpace R X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
  (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
  (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,R) ⊤ e)

include he in
theorem ox : PullsCoeff (oxCoeff R X) (oxCoeff Z Y) e (AddMonoidHom.id ℂ) := by
  intro y u hu
  change ∀ᶠ z in 𝓝 (e y), ContMDiffAt 𝓘(ℂ,R) 𝓘(ℂ,ℂ) ⊤ u z at hu
  change ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) ⊤ (u ∘ e) z
  filter_upwards [he.continuous.continuousAt.eventually hu] with z hz
  exact hz.comp z (he z)

def analyticForms (V : Opens S) :
    Forms (invCoeff f (analyticGerms E) (analyticCoordinates E)) (oxCoeff R X) (preOpen q.hf V) →
      Forms (invCoeff h (analyticGerms F) (analyticCoordinates F)) (oxCoeff Z Y)
        (preOpen q.hh (along g q.hg V)) :=
  q.pullForms (q.inv (analyticCoordinates E) (analyticCoordinates F) (analytic_pull E F g hg))
    (ox R Z he) V

theorem analyticEdge_pull (V : Opens S)
    (a : Forms (invCoeff f (analyticGerms E) (analyticCoordinates E))
      (oxCoeff R X) (preOpen q.hf V)) :
    liftSections q.hf (analyticCoordinates E) (analyticCoordinates F) (AddMonoidHom.id ℂ)
        q.hh q.he q.hg q.comm (analytic_pull E F g hg) V (edge q.hf V a) =
      edge q.hh (along g q.hg V) (q.analyticForms E F R Z hg he V a) := by
  rw [← q.pullSections_inv]
  exact q.edge_pull _ (ox R Z he) V a

theorem analyticToOx_pull (hf : ContMDiff 𝓘(ℂ,R) 𝓘(ℂ,E) ⊤ f)
    (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
    (V : Opens S) (u : continuousSections q.hf
      (invCoeff f (analyticGerms E) (analyticCoordinates E)) V) :
    q.pullSections (ox R Z he) V ((analyticToOx E R hf).mapSections q.hf V u) =
      (analyticToOx F Z hh).mapSections q.hh _
        (liftSections q.hf (analyticCoordinates E) (analyticCoordinates F) (AddMonoidHom.id ℂ)
          q.hh q.he q.hg q.comm (analytic_pull E F g hg) V u) := by
  rw [← q.pullSections_inv]
  exact q.mapSections_pull _ _ _ _ (fun _ => rfl) V u

end Analytic

end PullSquare

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
