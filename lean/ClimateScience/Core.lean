import Init

/-!
# Climate science, core

Textbook rules for the first gap problems, in Lean core only.
Every proof is complete.
-/

namespace ClimateScience.Core

/-! ## Problem 1: Planetary energy balance temperature

Rule: a planet absorbs solar flux `S * (1 - albedo)` over its disc and
re-radiates over its whole sphere, area 4 times the disc. Balance needs
absorbed flux per unit surface = `S * (1 - albedo) / 4`.
We work in whole percent for albedo and whole W/m^2 for the solar
constant, so the numerator `S * (100 - albedoPct)` is exact in Nat.
-/

/-- Solar constant in W/m^2, rounded textbook value. -/
def solarConstant : Nat := 1360

/-- Absorbed flux numerator: `solarConstant * (100 - albedoPct)`.
Divide by 100 for the albedo fraction and by 4 for the sphere. -/
def absorbedNumerator (albedoPct : Nat) : Nat :=
  solarConstant * (100 - albedoPct)

/-- Earth albedo is about 30 percent. -/
def earthAlbedoPct : Nat := 30

theorem absorbed_earth : absorbedNumerator earthAlbedoPct = 95200 := by
  rfl

theorem absorbed_no_albedo : absorbedNumerator 0 = 136000 := by
  rfl

theorem absorbed_full_albedo : absorbedNumerator 100 = 0 := by
  rfl

/-- Higher albedo never increases absorbed flux, for albedo at most 100. -/
theorem absorbed_mono {a b : Nat} (ha : a ≤ 100) (hb : b ≤ 100) (h : a ≤ b) :
    absorbedNumerator b ≤ absorbedNumerator a := by
  unfold absorbedNumerator solarConstant
  omega

/-- Balance check in numerator units: absorbed equals outgoing. -/
def isBalanced (albedoPct outgoingNumerator : Nat) : Prop :=
  absorbedNumerator albedoPct = outgoingNumerator

theorem earth_balanced : isBalanced earthAlbedoPct 95200 := by
  unfold isBalanced
  exact absorbed_earth

/-! ## Problem 2: Greenhouse gas absorption bands

Rule: greenhouse gases absorb infrared in specific bands and are
transparent in the atmospheric window (about 8 to 12 micrometres).
Carbon dioxide absorbs strongly near 15 micrometres, methane near
7.7 micrometres (modelled here by the 8 band edge as absorbing for
water vapour and not for carbon dioxide in the window).
Bands are modelled as whole micrometre labels 8, 12, and 15.
-/

inductive GreenhouseGas where
  | carbonDioxide | methane | waterVapour
  deriving DecidableEq, Repr

/-- Does the gas absorb infrared at this wavelength (micrometres)? -/
def absorbsAt : GreenhouseGas → Nat → Bool
  | .carbonDioxide, 15 => true
  | .carbonDioxide, _ => false
  | .methane, 8 => true
  | .methane, _ => false
  | .waterVapour, 8 => true
  | .waterVapour, 12 => true
  | .waterVapour, 15 => true
  | .waterVapour, _ => false

theorem co2_absorbs_15 : absorbsAt .carbonDioxide 15 = true := by rfl

theorem co2_window_transparent : absorbsAt .carbonDioxide 12 = false := by rfl

theorem co2_window8_transparent : absorbsAt .carbonDioxide 8 = false := by rfl

theorem methane_absorbs_8 : absorbsAt .methane 8 = true := by rfl

theorem methane_not_15 : absorbsAt .methane 15 = false := by rfl

theorem water_absorbs_12 : absorbsAt .waterVapour 12 = true := by rfl

/-- Number of the three sampled bands a gas absorbs in. -/
def absorbedBandCount (g : GreenhouseGas) : Nat :=
  [8, 12, 15].filter (fun w => absorbsAt g w) |>.length

theorem co2_band_count : absorbedBandCount .carbonDioxide = 1 := by rfl

theorem water_band_count : absorbedBandCount .waterVapour = 3 := by rfl

/-! ## Problem 3: Albedo feedback sign

Rule: a rise in albedo reflects more sunlight, so absorbed flux falls
and the surface cools: the plain albedo feedback is damping
(negative). The ice albedo loop is the opposite case: warming melts
ice, albedo falls, absorption rises, so that loop is amplifying.
Signs are +1 for amplifying and -1 for damping, as in Floor.
-/

inductive FeedbackKind where
  | albedoIncrease | iceMelt
  deriving DecidableEq, Repr

/-- Sign factor of each feedback: -1 damping, +1 amplifying. -/
def feedbackFactor : FeedbackKind → Int
  | .albedoIncrease => -1
  | .iceMelt => 1

theorem albedo_feedback_damping : feedbackFactor .albedoIncrease = -1 := by rfl

theorem ice_feedback_amplifying : feedbackFactor .iceMelt = 1 := by rfl

/-- Temperature contribution of a feedback: factor times magnitude. -/
def feedbackEffect (k : FeedbackKind) (magnitude : Int) : Int :=
  feedbackFactor k * magnitude

theorem albedo_effect_cools (m : Int) (hm : 0 < m) :
    feedbackEffect .albedoIncrease m < 0 := by
  show (-1 : Int) * m < 0
  omega

theorem ice_effect_warms (m : Int) (hm : 0 < m) :
    0 < feedbackEffect .iceMelt m := by
  show (0 : Int) < 1 * m
  omega

theorem albedo_effect_value : feedbackEffect .albedoIncrease 5 = -5 := by rfl

/-! ## Problem 4: Stefan-Boltzmann emission step

Rule: emitted flux is `sigma * T^4`. Doubling the absolute temperature
multiplies emission by `2^4 = 16`. We prove the fourth-power step in
Nat with sigma scaled to 1 unit, which isolates the T^4 law.
-/

/-- Emission in scaled units: `T^4`, written as `t * t * t * t`. -/
def emission (t : Nat) : Nat := t * t * t * t

theorem emission_one : emission 1 = 1 := by rfl

theorem emission_two : emission 2 = 16 := by rfl

theorem emission_doubling (t : Nat) : emission (2 * t) = 16 * emission t := by
  unfold emission
  have h : (2 * t) * (2 * t) * (2 * t) * (2 * t)
      = (2 * 2 * 2 * 2) * (t * t * t * t) := by ac_rfl
  rw [h]

end ClimateScience.Core
