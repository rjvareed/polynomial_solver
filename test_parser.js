// Tests for static/parser.js.  Run with:  node test_parser.js
const assert = require("assert");
global.window = {};
require("./static/parser.js");
const { parse, toText } = window.PolyParser;

const ok = [
  ["x^5 - 5x + 12", ["1", "0", "0", "0", "-5", "12"]],
  ["x^5-5x+12=0", ["1", "0", "0", "0", "-5", "12"]],
  ["2x^3 = 3/4 x - 1", ["2", "0", "-3/4", "1"]],
  ["(x^2+1)(x^3-2)", ["1", "0", "1", "-2", "0", "-2"]],
  ["x⁶ − 2", ["1", "0", "0", "0", "0", "0", "-2"]],
  ["x**4 + 1", ["1", "0", "0", "0", "1"]],
  ["0.5x^2 - 1.25", ["1/2", "0", "-5/4"]],
  ["-x^2 + 3", ["-1", "0", "3"]],
  ["3(x+1)(x-2)", ["3", "-3", "-6"]],
  ["(x+1)^3", ["1", "3", "3", "1"]],
  ["x^2/2 - x/3 + 1/6", ["1/2", "-1/3", "1/6"]],
  ["1/2x", ["1/2", "0"]],
  ["x^3 = x", ["1", "0", "-1", "0"]],
  ["t^4 - 10t^2 + 1", ["1", "0", "-10", "0", "1"]],
  ["2*x*x*x - 4", ["2", "0", "0", "-4"]],
  ["x^6 - (x^3 - 1)^2", ["2", "0", "0", "-1"]],
  ["1 0 0 0 15 12", ["1", "0", "0", "0", "15", "12"]],
  ["1, -3/2, 0.5", ["1", "-3/2", "1/2"]],
  ["x(x-1)(x-2)(x-3)(x-4)(x-5)", ["1", "-15", "85", "-225", "274", "-120", "0"]],
  ["--x^2 + +1", ["1", "0", "1"]],
  ["x^7 - 7x + 3", ["1", "0", "0", "0", "0", "0", "-7", "3"]],
  ["(x^4 + x + 1)^2 - 2(x^2 + 1)^2", ["1", "0", "0", "2", "0", "0", "-3", "2", "-1"]],
  ["x⁸ = 2", ["1", "0", "0", "0", "0", "0", "0", "0", "-2"]],
  ["(x^3 - 2)^3 - 2", ["1", "0", "0", "-6", "0", "0", "12", "0", "0", "-10"]],
  ["x⁹ - x = 1", ["1", "0", "0", "0", "0", "0", "0", "0", "-1", "-1"]],
  ["(x^5 - 1)^2 - 3", ["1", "0", "0", "0", "0", "-2", "0", "0", "0", "0", "-2"]],
  ["x¹⁰ = 2x + 1", ["1", "0", "0", "0", "0", "0", "0", "0", "0", "-2", "-1"]],
  ["2^3 x - 1", ["8", "-1"]],
  ["x^(2) - 2", ["1", "0", "-2"]],
  ["x^11 - 2", ["1", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-2"]],
  ["(x^6)^6 - 1", ["1", ...Array(35).fill("0"), "-1"]],
  ["x^60 + x", ["1", ...Array(58).fill("0"), "1", "0"]],
];
for (const [text, coeffs] of ok) {
  const got = parse(text);
  assert.deepStrictEqual(got.coeffs, coeffs, text);
  assert.strictEqual(got.degree, coeffs.length - 1, text);
  assert.deepStrictEqual(parse(toText(got.coeffs)).coeffs, coeffs, "round trip of " + text);
}
assert.strictEqual(parse("t^4 - 10t^2 + 1").variable, "t");
assert.strictEqual(toText(["1", "0", "-5", "12"]), "x^3 - 5x + 12");
assert.strictEqual(toText(["-1/2", "0", "3/4"]), "-(1/2)x^2 + 3/4");

const bad = [
  ["", /Type a polynomial/], ["   ", /Type a polynomial/], ["7", /constant/], ["x - x", /0 = 0/], ["x^61 + 1", /too large/],
  ["x^2 + y", /single variable/], ["x^2 / x", /only possible by a number/], ["x^-1", /whole numbers/], ["x^1.5", /whole numbers/],
  ["(x+1", /closing parenthesis is missing/], ["x+1)", /without an opening/], ["x = 1 = 2", /single = sign/], ["x + ", /ends too early/],
  ["x^2 + $", /not something a polynomial can contain/], ["x/0", /Division by zero/], ["sin(x)", /single variable/],
  ["x^999", /too large/], ["(x^6)^11", /too high a degree/], ["(x^9)^9", /too high a degree/], ["0 1 2", /must not be zero/],
  ["x + " + "9".repeat(60), /too large/],
];
for (const [text, pattern] of bad) {
  assert.throws(() => parse(text), pattern, JSON.stringify(text));
}
console.log(`parser: ${ok.length} valid and ${bad.length} invalid inputs behave as expected`);
